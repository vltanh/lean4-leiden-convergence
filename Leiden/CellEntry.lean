module

public import Leiden.Modularity

@[expose] public section

/-! Project the initial queue onto one clique. The nonsingleton pile
is empty until the first pair. The requeue condition explicitly
accounts for the partner displaced during a switch of anchors. -/
namespace Leiden.CellEntry
open Finset
variable {V : Type*} [DecidableEq V]

/-- Even the two-edge lower bound beats every outside offer. -/
theorem two_edges {d vol M edges out : ℝ} (hm : 0 < M)
    (h : d*vol < M) (he : 2 ≤ edges) (ho : out ≤ 1) :
    out < edges-d*vol/M := by
  have hp : d*vol/M < 1 := by rwa [div_lt_one hm]
  linarith

theorem prefer_anchor {M d a b : ℝ} (hm : 0 < M) (hd : 0 < d) (h : a < b) :
    1-d*b/M < 1-d*a/M := by
  exact sub_lt_sub_left (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hd) hm) _

/-- A cell projection records the live pile and the pending vertices.
Additional neighbors may be appended in any order. -/
structure Cell (V : Type*) where
  pile : Finset V
  queued : Finset V

inductive Step : Cell V → Cell V → Prop where
  | pair {x y : Cell V} {i j : V} (empty : x.pile = ∅) (new : y.pile = {i,j})
      (rest : x.queued.erase i ⊆ y.queued) : Step x y
  | join {x y : Cell V} {i : V} (new : y.pile = insert i x.pile)
      (rest : x.queued.erase i ⊆ y.queued) : Step x y
  | switch {x y : Cell V} {i j k : V} (old : x.pile = {i,j}) (new : y.pile = {i,k})
      (rest : x.queued.erase i ⊆ y.queued) (again : j ∈ y.queued) : Step x y
  | stay {x y : Cell V} {i : V} (inPile : i ∈ x.pile) (same : y.pile = x.pile)
      (rest : x.queued.erase i ⊆ y.queued) : Step x y

theorem pending {x y : Cell V} (h : Step x y) :
    x.pile ∪ x.queued ⊆ y.pile ∪ y.queued := by
  intro v hv
  have keep {i : V} (hq : x.queued.erase i ⊆ y.queued)
      (inext : i ∈ y.pile) (hin : v ∈ x.queued) : v ∈ y.pile ∪ y.queued := by
    by_cases hvi : v = i
    · exact mem_union_left _ (hvi.symm ▸ inext)
    exact mem_union_right _ (hq (mem_erase.mpr ⟨hvi, hin⟩))
  rcases mem_union.mp hv with h₁|h₂
  · cases h with
    | pair e _ _ => simp [e] at h₁
    | join e _ => exact mem_union_left _ (e.symm ▸ mem_insert_of_mem h₁)
    | switch e a _ b =>
      simp only [e, mem_insert, mem_singleton] at h₁
      rcases h₁ with rfl|rfl <;> simp [a,b]
    | stay _ e _ => exact mem_union_left _ (e.symm ▸ h₁)
  · cases h with
    | pair _ e r => exact keep r (by simp [e]) h₂
    | join e r => exact keep r (by simp [e]) h₂
    | switch _ e r _ => exact keep r (by simp [e]) h₂
    | stay a e r => exact keep r (by rwa [e]) h₂

theorem complete (C : Finset V) (x : ℕ → Cell V) (n : ℕ)
    (start : (x 0).queued = C) (moves : ∀ i < n, Step (x i) (x (i+1)))
    (endQueue : (x n).queued = ∅) (inside : (x n).pile ⊆ C) :
    (x n).pile = C := by
  have h : ∀ i ≤ n, C ⊆ (x i).pile ∪ (x i).queued := by
    intro i hi
    induction i with
    | zero => rw [start]; exact subset_union_right
    | succ i ih => exact (ih (by omega)).trans (pending (moves i hi))
  have he := h n le_rfl
  rw [endQueue, union_empty] at he
  exact Subset.antisymm inside he
end Leiden.CellEntry
