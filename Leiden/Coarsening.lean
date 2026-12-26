module

public import Leiden.Typical

@[expose] public section

/-! Singleton attachments on red/blue block counts, followed by
arbitrary relabellings and unions of the resulting blocks. -/
namespace Leiden.Coarsening
open Finset Leiden.Landscape

structure State where
  ids : Finset ℕ
  red : ℕ → ℕ
  blue : ℕ → ℕ

def State.value (x : State) := ∑ i ∈ x.ids, score (x.red i) (x.blue i)

/-- The source label becomes empty. Only the target can change
among the other blocks. A monochromatic singleton has value zero. -/
structure Join (x y : State) (i j : ℕ) : Prop where
  source : i ∈ x.ids
  dest : j ∈ x.ids
  different : j ≠ i
  remove : y.ids = x.ids.erase i
  one : x.red i + x.blue i = 1
  r : y.red j = x.red j + x.red i
  b : y.blue j = x.blue j + x.blue i
  keep : ∀ k ∈ x.ids, k ≠ i → k ≠ j → y.red k = x.red k ∧ y.blue k = x.blue k

theorem join_value {x y : State} {i j : ℕ} (h : Join x y i j) :
    y.value + score (x.red j) (x.blue j) =
    x.value + score (y.red j) (y.blue j) := by
  have h0 : score (x.red i) (x.blue i) = 0 := by
    have hi := h.one
    have hmin := minority (x.red i) (x.blue i)
    omega
  have hj := mem_erase.mpr (And.intro h.different h.dest)
  have he : (∑ k ∈ (x.ids.erase i).erase j, score (x.red k) (x.blue k)) =
      ∑ k ∈ (x.ids.erase i).erase j, score (y.red k) (y.blue k) := by
    apply sum_congr rfl
    intro k hk
    simp only [mem_erase] at hk
    obtain ⟨er, eb⟩ := h.keep k hk.2.2 hk.2.1 hk.1
    rw [er, eb]
  unfold State.value
  rw [h.remove, ← add_sum_erase x.ids _ h.source, h0,
    ← add_sum_erase (x.ids.erase i) (fun k => score (x.red k) (x.blue k)) hj,
    ← add_sum_erase (x.ids.erase i) (fun k => score (y.red k) (y.blue k)) hj, he]
  omega

theorem monotone {x y : State} {i j : ℕ} (h : Join x y i j) :
    x.value ≤ y.value := by
  have he := join_value h
  rw [h.r,h.b] at he
  have hi := h.one
  have hs := increment (x.red j) (x.blue j)
  rcases Nat.eq_zero_or_pos (x.red i) with h0|h0
  · simp only [h0, show x.blue i = 1 by omega, Nat.add_zero] at he
    omega
  · simp only [show x.red i = 1 by omega, show x.blue i = 0 by omega, Nat.add_zero] at he
    omega

/-- A history counts the visits that strictly increase the score.
Skips, stays and operations outside the core may be omitted. -/
inductive History : State → ℕ → State → Prop where
  | start (x) : History x 0 x
  | next {x y z i j s} (run : History x s y) (act : Join y z i j) :
      History x (s + if score (y.red j) (y.blue j) < score (z.red j) (z.blue j)
        then 1 else 0) z

theorem paid {x y : State} {s : ℕ} (run : History x s y) : s ≤ y.value := by
  induction run with
  | start => omega
  | next _ act ih =>
    have h := join_value act
    have hp := monotone act
    split <;> omega

/-- At higher levels the labels may be recomputed by arbitrary maps.
Each final label still selects a union of first-refinement blocks. -/
def labels (steps : List (ℕ → ℕ)) := steps.foldl (fun f g => g ∘ f) id

def outcome {x y : State} {s : ℕ} (run : History x s y)
    (steps : List (ℕ → ℕ)) (label : ℕ) : Leiden.Typical.Leaf s where
  blocks := y.ids
  chosen := y.ids.filter (fun i => labels steps i = label)
  red := y.red
  blue := y.blue
  progress := paid run

theorem final_errors {x y : State} {s : ℕ} (run : History x s y)
    (steps : List (ℕ → ℕ)) (label : ℕ) :
    s ≤ 3 * Leiden.Typical.errors (outcome run steps label) := by
  exact (paid run).trans (union_obstruction _ _ _ _)
end Leiden.Coarsening
