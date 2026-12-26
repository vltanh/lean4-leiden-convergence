module

public import Leiden.Singleton

@[expose] public section

/-! Reading the matching scale directly from the graph order.
Within a pair, adjacency is one and a different pair receives
at most one edge. This implies the local score comparison for
every possible free or already formed target. -/
namespace Leiden.Layout
open Finset Real Leiden.CubicCuts Leiden.General Leiden.Dyadic Leiden.HeapGrowth
noncomputable section

theorem low_bits (x y j : ℕ) : x ^^^ y < 2^j ↔ x / 2^j = y / 2^j := by
  have h (x y : ℕ) : x ^^^ y = 0 ↔ x = y := by
    constructor
    · intro e
      have he := congrArg (fun t => x ^^^ t) e
      simpa [← Nat.xor_assoc,eq_comm] using he
    · rintro rfl
      exact Nat.xor_self x
  rw [← h, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  simp

theorem tie {x y z j : ℕ} (near : x/2^j = y/2^j) (far : x/2^j ≠ z/2^j) :
    x ^^^ y < x ^^^ z := by
  exact lt_of_lt_of_le ((low_bits x y j).mpr near)
    (le_of_not_gt (mt (low_bits x z j).mp far))

def block (j i : ℕ) := Ico (i*2^j) ((i+1)*2^j)

theorem length_block (j i : ℕ) : (block j i).card = 2^j := by
  simp [block,Nat.card_Ico,add_mul]

theorem pair_score (G : Ring) (A B : SetV) :
    interaction G.w A B = interaction G.edge A B - 3*A.card*B.card/G.n := by
  unfold Ring.w
  rw [Leiden.Modularity.pair_sum]
  simp only [sum_const,nsmul_eq_mul]
  ring

def pen (G : Ring) (j : ℕ) := 3*(2:ℝ)^j*2^j/G.n

theorem sibling (G : Ring) (j x y : ℕ)
    (edge : interaction G.edge (block j x) (block j y) = 1) :
    interaction G.w (block j x) (block j y) = 1 - pen G j := by
  rw [pair_score, edge,length_block,length_block]
  simp [pen]

theorem competitor (G : Ring) (j x : ℕ) (B : SetV)
    (size : 2^j ≤ B.card) (one : interaction G.edge (block j x) B ≤ 1) :
    interaction G.w (block j x) B ≤ 1 - pen G j := by
  have np := G.np
  have h : (2:ℝ)^j ≤ B.card := by exact_mod_cast size
  rw [pair_score,length_block]
  apply sub_le_sub one
  unfold pen
  push_cast
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) np.le

/-- At level j there are floor(n/2^(j+1)) complete pairs. The
certificate below also requires exact divisibility. -/
theorem contraction_budget (n d : ℕ) :
    ∑ j ∈ range d, ((n/2^(j+1):ℕ):ℝ) ≤ n := by
  let r := fun j : ℕ => (n:ℝ)/2^j
  have h (j : ℕ) (_ : j ∈ range d) : ((n/2^(j+1):ℕ):ℝ) ≤ r j-r (j+1) := by
    apply (Nat.cast_div_le (m:=n) (n:=2^(j+1)) (α:=ℝ)).trans
    unfold r
    push_cast
    rw [pow_succ]
    apply le_of_eq
    field_simp
    ring
  apply (sum_le_sum h).trans
  rw [sum_range_sub']
  have hp : 0 ≤ r d := by unfold r; positivity
  simpa [r] using (sub_le_self (r 0) hp)

/-- Bounds on the number of exposed priority bits from heap depths.
Here count j is the number of units j levels above the leaves. -/
theorem heap_sum (d : ℕ) :
    ∑ j ∈ range d, ((j:ℝ)+1)/2^j = 4-2*((d:ℝ)+2)/2^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_range_succ,ih,pow_succ]
    push_cast
    field_simp
    ring

theorem heap_budget {n : ℝ} (hn : 0 < n) (d : ℕ) (count : ℕ → ℝ)
    (h : ∀ j ∈ range d, count j ≤ (n/2^111)/2^j) :
    ∑ j ∈ range d, count j*((j:ℝ)+1) ≤ n/10^29 := by
  have e (j : ℕ) (hj : j ∈ range d) :
      count j*((j:ℝ)+1) ≤ (n/2^111)*(((j:ℝ)+1)/2^j) := by
    apply (mul_le_mul_of_nonneg_right (h j hj) (by positivity : 0 ≤ (j:ℝ)+1)).trans
    exact le_of_eq (by ring)
  apply (sum_le_sum e).trans
  rw [← mul_sum, heap_sum]
  have h0 : 0 ≤ 2*((d:ℝ)+2)/2^d := by positivity
  apply (mul_le_mul_of_nonneg_left (sub_le_self (4:ℝ) h0)
    (by positivity : 0 ≤ n/2^111)).trans
  linarith

structure Order (G : Ring) (a : Entry) where
  n : ℕ
  n_eq : G.n = n
  full : 2^111 ∣ n
  levels : a.scales = range 111
  pairs : ∀ j ∈ a.scales, (a.level j).pairs = range (n / 2^(j+1))
  score : ∀ j ∈ a.scales, (a.level j).penalty = pen G j
  units : a.heap.units = range (n/2^111)
  d : ℕ
  count : ℕ → ℝ
  inventory : ∑ i ∈ a.heap.units, ((a.heap.rank i : ℝ)+1) =
    ∑ j ∈ range d, count j*((j:ℝ)+1)
  shape : ∀ j ∈ range d, count j ≤ (G.n/2^111)/2^j

theorem size {G : Ring} {a : Entry} (o : Order G a) : Size a G.n := by
  constructor
  · calc
      _ = ∑ j ∈ a.scales, ((o.n/2^(j+1):ℕ):ℝ) := by
        apply sum_congr rfl
        intro j hj
        rw [o.pairs j hj,card_range]
      _ ≤ G.n := by rw [o.levels,o.n_eq]; exact contraction_budget o.n _
  · rw [o.inventory]
    exact heap_budget G.np o.d o.count o.shape

end
end Leiden.Layout
