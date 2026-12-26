module

public import Leiden.Shuffle

@[expose] public section

/-! From nonnegative modularity merges in a shuffled scan to the
marked-pair obstruction. Blocks use their actual vertex sets. -/
namespace Leiden.ActualScan
open Finset Real Leiden.CubicCuts Leiden.Mask Leiden.RefineTrace Leiden.BallTrace
  Leiden.Shuffle Leiden.General
noncomputable section

variable {G : Ring} {m : ℕ} {i : ℕ}

/-- Assign each retained center to slot zero, and the other vertices
of its closed two-ball to the remaining slots. Real vertices outside
the balls may use residual positions. -/
structure Padding (G : Ring) (m : ℕ) where
  code : ℕ → Pop (centers G) m
  atZero : ∀ a : ↥(centers G), code a.val = .inl (a,0)
  covers : ∀ i ∈ G.cores, ∀ a : ↥(centers G), a.val ∈ G.pack i →
    ∀ x ∈ G.core i, ball G a.val x → ∃ j, code x = .inl (a,j)
  simple : ∀ a b, G.edge a b = 0 ∨ G.edge a b = 1
  edge : ∀ i ∈ G.cores, ∀ a ∈ G.pack i, Adj G a (G.mate a)

theorem neighbor (pad : Padding G m) {a : ℕ} {B : SetV} (hne : B.Nonempty)
    (score : 0 ≤ interaction G.w {a} B) :
    ∃ b ∈ B, Adj G a b := by
  by_contra! h
  have z : interaction G.edge {a} B = 0 := by
    simp only [interaction,sum_singleton]
    exact sum_eq_zero fun b hb => (pad.simple a b).resolve_right (h b hb)
  rw [Leiden.Layout.pair_score,z,card_singleton] at score
  have hn := G.np
  have hb := card_pos.mpr hne
  have e : 0 < 3*((1:ℕ):ℝ)*B.card/G.n := by positivity
  linarith

/-- Only the first interval when all neighbors are free is needed.
Elsewhere the choice can be adversarial, subject to nonnegative gain. -/
inductive Merge (G : Ring) (a : ℕ) (p : Labels) : Labels → Prop where
  | stay : Merge G a p p
  | join (B : SetV) (ne : B.Nonempty) (label : ℕ) (block : ∀ x ∈ B, p x = label)
      (free : Free p a) (score : 0 ≤ interaction G.w {a} B) :
      Merge G a p (Function.update p a label)

theorem visit (pad : Padding G m) {a : ℕ} {p q : Labels} (h : Merge G a p q) :
    Visit G a p q := by
  cases h with
  | stay => exact .pass
  | join B ne label block free score =>
    obtain ⟨b,hb,adj⟩ := neighbor pad ne score
    rw [← block b hb]
    exact .join b adj free

abbrev Input (G : Ring) (m : ℕ) := Raw (centers G) m

structure Sample (G : Ring) (r : Input G m) where
  β : ℝ
  nonneg : 0 ≤ β
  u : ℕ → ℝ
  remainder : ∀ a : ↥(centers G), ∃ v : ℝ, 0 ≤ v ∧ v < 1 ∧
    u a.val = ((r.2 a).val + v)/4

def law (g : Geometry G) (big : 3 ≤ G.n) (pad : Padding G m)
    (hi : i ∈ G.cores) {r : Input G m} (s : Sample G r) : Law G i where
  β := s.β
  nonneg := s.nonneg
  large := big
  u := s.u
  mate := pad.edge _ hi
  separate := by
    intro a ha he
    have h := g.targets i hi ha
    rw [← he] at h
    exact disjoint_left.mp (g.disjoint _ hi) (g.endpoints _ hi ha) h

variable {r : Input G m}
inductive Pass (s : Sample G r) (i : ℕ) : Labels → List ℕ → Labels → Prop where
  | endScan (p) : Pass s i p [] p
  | step {a p q xs out} (merge : Merge G a p q)
      (first : a ∈ G.pack i → (∀ z, Near G a z → Free p z) →
        let w := exp (s.β*(1-3/G.n))
        s.u a < w/(1+3*w) → q = Function.update p a (p (G.mate a)))
      (more : Pass s i q xs out) : Pass s i p (a::xs) out

theorem scan (g : Geometry G) (big : 3 ≤ G.n) (pad : Padding G m)
    (hi : i ∈ G.cores) {s : Sample G r} {p q : Labels} {xs : List ℕ}
    (h : Pass s i p xs q) : Scan (law g big pad hi s) p xs q := by
  induction h with
  | endScan p => exact .done _
  | @step a p q xs out merge first _ ih =>
    refine .step (visit pad merge) ?_ ih
    intro ha free
    unfold pick
    split
    next he => exact first ha free ((lt_div_iff₀ (by positivity)).mpr he)
    next => rfl

/-- The word is the core restriction of the shuffled population,
after dummies have been deleted. -/
structure Record (pad : Padding G m) (r : Input G m) (i : ℕ) where
  s : Sample G r
  order : List ℕ
  complete : ∀ x, x ∈ order ↔ x ∈ G.core i
  sorted : order.Pairwise (fun x y => pos r (pad.code x) < pos r (pad.code y))
  final : Labels
  steps : Pass s i id order final

def roundOf (g : Geometry G) (big : 3 ≤ G.n) {pad : Padding G m}
    (hi : i ∈ G.cores) (rec : Record pad r i) : Round G i (draw r) where
  law := law g big pad hi rec.s
  order := rec.order
  nodup := rec.sorted.imp (fun {_ _} h e => by subst_vars; exact Nat.lt_irrefl _ h)
  all := fun a ha => (rec.complete _).mpr (mem_union_left _ (g.endpoints i hi ha))
  final := rec.final
  trace := scan g big pad hi rec.steps
  ranks := by
    intro a ha front back he x hx hb
    have h' := rec.sorted
    rw [he,List.pairwise_append] at h'
    have hlt := h'.2.2 x hx a.val (by simp)
    obtain ⟨j,eq⟩ := pad.covers _ hi a ha x
      ((rec.complete x).mp (by rw [he];simp [hx])) hb
    rw [eq,pad.atZero] at hlt
    change 0 < (earliest r a).val
    by_contra! hz
    have e : earliest r a = 0 := Fin.ext (by simp;omega)
    have h := first r a j
    rw [e] at h
    exact hlt.not_ge h
  sample := by
    intro a _
    obtain ⟨v,_,hv,e⟩ := rec.s.remainder a
    change rec.s.u a.val < ((r.2 a).val + (1:ℝ))/4
    rw [e]
    linarith

end
end Leiden.ActualScan
