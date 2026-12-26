module

public import Leiden.Mask

@[expose] public section
/-! The local-ball coupling for cubic refinement. A joining singleton
points to a representative neighbor in the target. Moves outside
the ball cannot destroy a singleton in its interior. -/
namespace Leiden.RefineTrace
open Real Finset Leiden.CubicCuts Leiden.Mask
noncomputable section

abbrev Labels := ℕ → ℕ
def Free (p : Labels) (z : ℕ) := ∀ a, p a = z ↔ a = z
def Grows (p q : Labels) := ∀ x y, p x = p y → q x = q y
def Adj (G : Ring) (a b : ℕ) := G.edge a b = 1

inductive Visit (G : Ring) (x : ℕ) (p : Labels) : Labels → Prop where
  | pass : Visit G x p p
  | join (y : ℕ) (edge : Adj G x y) (alone : Free p x) :
      Visit G x p (Function.update p x (p y))

theorem persists {G : Ring} {p q : Labels} {x : ℕ} (h : Visit G x p q) :
    Grows p q := by
  cases h with
  | pass => exact fun _ _ e => e
  | join y _ hf =>
    intro a b e
    have ex : p x = x := (hf x).mpr rfl
    by_cases ha : a = x
    · have hb : b = x := (hf b).mp (e.symm.trans (ha ▸ ex))
      rw [ha,hb]
    by_cases hb : b = x
    · exact (ha ((hf a).mp (e.trans (hb ▸ ex)))).elim
    simpa [Function.update, ha, hb]

theorem untouched {G : Ring} {p q : Labels} {x z : ℕ} (h : Visit G x p q)
    (hx : x ≠ z) (hne : ¬Adj G x z) (hp : Free p z) : Free q z := by
  cases h with
  | pass => exact hp
  | join y hy _ =>
    intro a
    by_cases ha : a = x
    · subst a
      have ny : y ≠ z := fun e => hne (e ▸ hy)
      simp [hp y, hx, ny]
    · simpa [Function.update, ha] using hp a

inductive Visits (G : Ring) : Labels → List ℕ → Labels → Prop where
  | nil (p) : Visits G p [] p
  | cons {p q r x xs} (one : Visit G x p q) (more : Visits G q xs r) :
      Visits G p (x::xs) r

theorem after {G : Ring} {p q : Labels} {xs : List ℕ} (h : Visits G p xs q) :
    Grows p q := by
  induction h with
  | nil => exact fun _ _ e => e
  | cons one _ ih => exact fun x y e => ih x y (persists one x y e)

theorem before {G : Ring} {p q : Labels} {xs : List ℕ} {z : ℕ}
    (h : Visits G p xs q) (hp : Free p z)
    (away : ∀ x ∈ xs, x ≠ z ∧ ¬Adj G x z) : Free q z := by
  induction h with
  | nil => exact hp
  | @cons p q r x xs one _ ih =>
    have e := away x (by simp)
    exact ih (untouched one e.1 e.2 hp) (fun a ha => away a (by simp [ha]))

/-- Priority rank one in the padded ball makes every one of these
nodes free. The interval for the marked partner is placed first. -/
def Near (G : Ring) (a z : ℕ) := a = z ∨ Adj G a z

def pick (w u : ℝ) (x y : ℕ) (p other : Labels) :=
  if u*(1+3*w) < w then Function.update p x (p y) else other

structure Mark (G : Ring) (a : ℕ) (out : Labels) where
  earlier : List ℕ
  later : List ℕ
  p : Labels
  other : Labels
  u : ℝ
  β : ℝ
  cold : 0 ≤ β
  large : 3 ≤ G.n
  partner : a ≠ G.mate a
  edge : Adj G a (G.mate a)
  rank : ∀ z, Near G a z → ∀ x ∈ earlier, x ≠ z ∧ ¬Adj G x z
  quarter : u < 1/4
  first : Visits G id earlier p
  last : (∀ z, Near G a z → Free p z) → Visits G (pick (exp (β*(1-3/G.n))) u a (G.mate a) p other) later out

theorem closed_ball {G : Ring} {a : ℕ} {out : Labels} (m : Mark G a out) :
    ∀ z, Near G a z → Free m.p z :=
  fun z hz => before m.first (fun _ => Iff.rfl) (m.rank z hz)

theorem forced {G : Ring} {a : ℕ} {out : Labels} (m : Mark G a out) :
    out a = out (G.mate a) := by
  have h : 0 ≤ 1-3/G.n := sub_nonneg.mpr ((div_le_iff₀ G.np).mpr (by simpa using m.large))
  have hw := one_le_exp (mul_nonneg m.cold h)
  have e : m.u*(1+3*exp (m.β*(1-3/G.n))) < exp (m.β*(1-3/G.n)) := by
    nlinarith [m.quarter]
  apply after (m.last (closed_ball m))
  simp [pick, e, Ne.symm m.partner]

def higher (p : Labels) (layers : List Labels) : Labels :=
  layers.foldl (fun f g => g ∘ f) p

theorem through_levels (layers : List Labels) (p : Labels) :
    Grows p (higher p layers) := by
  induction layers generalizing p with
  | nil => exact fun _ _ e => e
  | cons f fs ih => exact fun x y e => ih (f ∘ p) x y (congrArg f e)

/-- The moving node of the first strict change can occur at any
finite level after the first refinement. -/
structure Change (G : Ring) (S : SetV) where
  i : ℕ
  hi : i ∈ G.cores
  refined : Labels
  history : List Labels
  label : ℕ
  marked : ∀ a ∈ S ∩ G.pack i, Mark G a refined
  Y : SetV
  dest : G.dst i Y
  improve : 0 < Leiden.General.delta G.w (G.core i) Y
    ((G.core i).filter (fun a => higher refined history a = label))

theorem cover {G : Ring} {S : SetV} (g : Geometry G) (x : Change G S) : Escape G S := by
  refine ⟨x.i,x.hi,_,filter_subset _ _,x.Y,x.dest,x.improve,?_⟩
  intro a ha
  have hh := (mem_inter.mp ha).2
  have hl : a ∈ G.core x.i := mem_union_left _ (g.endpoints x.i x.hi hh)
  have hr : G.mate a ∈ G.core x.i := mem_union_right _ (g.targets x.i x.hi hh)
  have e := through_levels x.history x.refined _ _ (forced (x.marked a ha))
  simp only [mem_filter,hl,hr,e]

end
end Leiden.RefineTrace
