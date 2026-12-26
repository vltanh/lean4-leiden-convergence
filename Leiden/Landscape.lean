module

public import Leiden.Modularity

@[expose] public section

/-! Modularity gap and the obstruction to a high-imbalance union.
The normalized ordinary imbalance y is expressed as a fraction of N. -/
namespace Leiden.Landscape
open Finset

theorem anchor_cut {l s u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ l)
    (hs : 0 ≤ s) (hs' : s ≤ 2) :
    |l*s-2*u| ≤ s*(l-u)+(2-s)*u := by
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg hs (sub_nonneg.mpr hu')]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs') hu]

theorem penalty {M x y : ℝ} (hm : 0 < M)
    (hx : 0 ≤ x) (hx' : x ≤ M/2) (hy : 0 ≤ y) (hy' : y ≤ M/2) :
    x*(M/2-x)/M - y*(M/2-y)/M ≤ |x-y|/2 := by
  rw [← sub_div, div_le_iff₀ hm, show x*(M/2-x)-y*(M/2-y)=(x-y)*(M/2-x-y) by ring]
  apply (le_abs_self _).trans
  rw [abs_mul, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)

noncomputable def loss (y : ℝ) := y/2 - (1+1/10^9)*y^2

theorem gap {y : ℝ} (lo : 1/10^6 ≤ y) (hi : y ≤ 1/2-1/10^6) :
    1/(3*10^6) ≤ loss y := by
  unfold loss
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

theorem low_loss {y p : ℝ} (hp : y/2 ≤ p) (hy : 0 ≤ y) (hi : y ≤ 1/10^6) :
    99*p/100 ≤ p-(1+1/10^9)*y^2 := by
  nlinarith

theorem dichotomy {ι : Type*} {S : Finset ι} (y : ι → ℝ)
    (hy : ∀ i ∈ S, 0 ≤ y i)
    (budget : ∑ i ∈ S, loss (y i) ≤ 3/10^9) :
    (∀ i ∈ S, y i < 1/10^6) ∨ ∃ i ∈ S, 1/2-1/10^6 < y i := by
  by_cases h : ∃ i ∈ S, 1/2-1/10^6 < y i
  · exact Or.inr h
  push Not at h
  left
  intro i hi
  by_contra! hi'
  have h0 : ∀ j ∈ S, 0 ≤ loss (y j) := by
    intro j hj
    unfold loss
    nlinarith [hy j hj, h j hj]
  have hu := single_le_sum h0 hi
  linarith [gap hi' (h i hi)]

/-- Twice the potential assigned to a block, so steps use integers. -/
def score (a b : ℕ) := 2 * min a b + if a*b ≠ 0 ∧ a ≠ b then 1 else 0

theorem increment (a b : ℕ) :
    score a b ≤ score (a+1) b ∧ score a b ≤ score a (b+1) ∧
    (0 < a+b → score a b < score (a+1) b ∨ score a b < score a (b+1)) := by
  cases a <;> cases b <;> simp [score, min_def]; split_ifs <;> omega

theorem minority (a b : ℕ) : score a b ≤ 3*min a b := by
  unfold score
  simp only [ne_eq, Nat.mul_eq_zero, min_def]
  split_ifs <;> omega

/-- The selected set T is any union of whole first-level blocks. -/
theorem union_obstruction {ι : Type*} [DecidableEq ι] (S T : Finset ι)
    (r b : ι → ℕ) :
    ∑ i ∈ S, score (r i) (b i) ≤
      3 * ((∑ i ∈ S ∩ T, b i) + ∑ i ∈ S \ T, r i) := by
  rw [← sum_inter_add_sum_sdiff S T (fun i => score (r i) (b i)), mul_add,
    mul_sum, mul_sum]
  apply add_le_add
  · exact sum_le_sum fun i _ => (minority _ _).trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  · exact sum_le_sum fun i _ => (minority _ _).trans (Nat.mul_le_mul_left _ (min_le_left _ _))

end Leiden.Landscape
