module

public import Leiden.Tickets

@[expose] public section

/-! One common ordered scan, not a separate history per center.
A favorable priority is computed from the actual preceding list
using the ticket's rank. Other vertices may use any legal edge. -/
namespace Leiden.BallTrace
open Finset Real Leiden.CubicCuts Leiden.RefineTrace Leiden.Tickets Leiden.Mask
noncomputable section

variable {G : Ring}

def ball (G : Ring) (a x : ℕ) : Prop :=
  ∃ z, Near G a z ∧ (x = z ∨ Adj G x z)

/-- The usual first cumulative sampling interval applies precisely
when the center and all its neighbors are still singleton labels. -/
structure Law (G : Ring) (i : ℕ) where
  β : ℝ
  nonneg : 0 ≤ β
  large : 3 ≤ G.n
  u : ℕ → ℝ
  mate : ∀ a ∈ G.pack i, Adj G a (G.mate a)
  separate : ∀ a ∈ G.pack i, a ≠ G.mate a

inductive Scan {i : ℕ} (l : Law G i) : Labels → List ℕ → Labels → Prop where
  | done (p) : Scan l p [] p
  | step {a p q xs out} (one : Visit G a p q)
      (sample : a ∈ G.pack i → (∀ z, Near G a z → Free p z) →
        q = pick (exp (l.β*(1-3/G.n))) (l.u a) a (G.mate a) p q)
      (more : Scan l q xs out) : Scan l p (a::xs) out

variable {i : ℕ} {l : Law G i} {p out : Labels} {xs : List ℕ}

theorem actions (h : Scan l p xs out) : Visits G p xs out := by
  induction h with
  | done => exact .nil _
  | step one _ _ ih => exact .cons one ih

theorem append {p q r : Labels} {xs ys : List ℕ} (h : Visits G p xs q)
    (k : Visits G q ys r) : Visits G p (xs ++ ys) r := by
  induction h with
  | nil => exact k
  | cons one _ ih => exact .cons one (ih k)

/-- Read off the position of a center in the actual visit word. -/
theorem at_center {a : ℕ} {front back : List ℕ}
    (h : Scan l p (front ++ a :: back) out) (ha : a ∈ G.pack i) :
    ∃ q r, Visits G p front q ∧ Visits G r back out ∧
      ((∀ z, Near G a z → Free q z) →
        r = pick (exp (l.β*(1-3/G.n))) (l.u a) a (G.mate a) q r) := by
  induction front generalizing p with
  | nil =>
    cases h with
    | step _ sample more => exact ⟨_,_,.nil _,actions more,sample ha⟩
  | cons x t ih =>
    cases h with
    | step one _ more =>
      obtain ⟨q,r,hq,hr,e⟩ := ih more
      exact ⟨q,r,.cons one hq,hr,e⟩

/-- The first coordinate of a ticket is the number of earlier
positions in its padded ball. The second encodes a sample quarter. -/
structure Round (G : Ring) (i : ℕ) (f : Seed (centers G)) where
  law : Law G i
  order : List ℕ
  nodup : order.Nodup
  all : ∀ a ∈ G.pack i, a ∈ order
  final : Labels
  trace : Scan law id order final
  ranks : ∀ a : ↥(centers G), a.val ∈ G.pack i →
    ∀ front back : List ℕ, order = front ++ a.val :: back →
      ∀ x ∈ front, ball G a.val x → 0 < (f a).1.val
  sample : ∀ a : ↥(centers G), a.val ∈ G.pack i →
    law.u a.val < ((f a).2.val + (1:ℝ))/4

def project {f : Seed (centers G)} (r : Round G i f) (a : ℕ)
    (ha : a ∈ marks f ∩ G.pack i) : Mark G a r.final := by
  classical
  obtain ⟨hs,hp⟩ := mem_inter.mp ha
  let z : ↥(centers G) := ⟨a,contained f hs⟩
  have hwin : f z = win := (selected f z).mp hs
  have hex : ∃ fr bk : List ℕ, r.order = fr ++ a :: bk :=
    List.append_of_mem (r.all a hp)
  let fr := hex.choose
  let bk := hex.choose_spec.choose
  have horder : r.order = fr ++ a :: bk := hex.choose_spec.choose_spec
  have scan : Scan r.law id (fr ++ a :: bk) r.final := horder ▸ r.trace
  have e := at_center scan hp
  let beforeA := e.choose
  let afterA := e.choose_spec.choose
  have ee := e.choose_spec.choose_spec
  refine ⟨fr,bk,beforeA,afterA,r.law.u a,r.law.β,r.law.nonneg,r.law.large,
    r.law.separate a hp,r.law.mate a hp,?_,?_,ee.1,?_⟩
  · intro y hy x hx
    have h : ¬ball G a x := by
      intro hball
      have h := r.ranks z hp fr bk horder x hx hball
      simp [hwin,win] at h
    exact ⟨fun eq => h ⟨y,hy,.inl eq⟩,fun edge => h ⟨y,hy,.inr edge⟩⟩
  · have h := r.sample z hp
    simpa [hwin,win,z] using h
  · intro free
    exact (ee.2.2 free) ▸ ee.2.1

structure First (G : Ring) (f : Seed (centers G)) where
  i : ℕ
  hi : i ∈ G.cores
  round : Round G i f
  history : List Labels
  label : ℕ
  Y : SetV
  dest : G.dst i Y
  improve : 0 < Leiden.General.delta G.w (G.core i) Y
    ((G.core i).filter (fun a => higher round.final history a = label))

def convertFirst {f : Seed (centers G)} (m : First G f) : Change G (marks f) :=
  ⟨m.i,m.hi,m.round.final,m.history,m.label,project m.round,m.Y,m.dest,m.improve⟩

end
end Leiden.BallTrace
