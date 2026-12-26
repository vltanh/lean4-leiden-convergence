module

public import Leiden.Graph

@[expose] public section

/-! Finite inequalities for the fixed-resolution reduction.
The matrix is centered before the small number of pair changes.
The block construction and polynomial reduction are in the paper. -/
namespace Leiden
noncomputable section
open Finset

theorem anchor_cut (m v K c : ℤ) (hc : 0 ≤ c) (hm : c ≤ m)
    (hv : 0 ≤ v) (hz : v = 0 → c = 0) :
    0 ≤ 2*(m+1)*v-c ∧ (K-1-c < 0 ↔ K ≤ c) := by
  constructor
  · by_cases h : v = 0
    · simp [h,hz h]
    · nlinarith [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ v-1 by omega)]
  · omega

theorem seidel_gain (x y : ℕ) :
    0 < (x : ℤ)-y ↔ (y:ℤ)-x < 0 := by omega

variable {I J : Type*}

theorem gram_identity (A : Finset I) (Y : Finset J) (M : I → J → ℝ) :
    (∑ y ∈ Y, (∑ x ∈ A, M x y)^2) =
    ∑ x ∈ A, ∑ z ∈ A, ∑ y ∈ Y, M x y*M z y := by
  simp only [pow_two]
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

/-- The required discrepancy estimate from an upper bound on the
absolute row sums of the Gram matrix. No eigenvalue library is needed. -/
theorem rectangle {X A : Finset I} {Y B : Finset J} {M : I → J → ℝ} {D : ℝ}
    (hd : 0 ≤ D) (ha : A ⊆ X) (hb : B ⊆ Y)
    (hg : ∀ x ∈ X, ∑ z ∈ X, |∑ y ∈ Y, M x y * M z y| ≤ D^2) :
    2*|∑ y ∈ B, ∑ x ∈ A, M x y| ≤ D*((#A:ℝ)+#B) := by
  have hu : (∑ y ∈ B, (∑ x ∈ A, M x y)^2) ≤ (#A:ℝ)*D^2 := by
    apply (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => sq_nonneg _)).trans
    rw [gram_identity,← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro x hx
    apply le_trans _ (hg x (ha hx))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => abs_nonneg _))
    exact sum_le_sum (fun _ _ => le_abs_self _)
  have hcs := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (fun y => ∑ x ∈ A, M x y)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  have hv := hcs.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg #B))
  have hp := sq_nonneg (D*((#A:ℝ)-#B))
  have he : (2*|∑ y ∈ B, ∑ x ∈ A, M x y|)^2 ≤ (D*((#A:ℝ)+#B))^2 := by
    rw [mul_pow,sq_abs]
    nlinarith
  exact le_of_sq_le_sq he (by positivity)

/-- Round every nonconstant cloud. R is total minority size, a is the
internal coefficient, D bounds each cross rectangle and W counts edits. -/
theorem split_positive {cost internal crossCost edit a D N W R : ℝ}
    (he : cost = internal+crossCost+edit) (hi : a*R ≤ internal)
    (hc : -(N-1)*D*R ≤ crossCost) (hf : -W ≤ edit)
    (hr : 1 ≤ R) (hw : 0 ≤ W) (hs : W < a-(N-1)*D) : 0 < cost := by
  have hh := mul_lt_mul_of_pos_right hs (show 0 < R by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hr hw]

/-- At fixed resolution a cut with negative centered pair sum is
equivalently a profitable split. -/
theorem split_iff {edges pairs γ : ℝ} :
    edges - γ*pairs < 0 ↔ 0 < γ*pairs-edges := by constructor <;> intro h <;> linarith

end
end Leiden
