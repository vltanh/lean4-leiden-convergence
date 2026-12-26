module

public import Leiden.SparseOrder
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section

namespace Leiden.Modularity
open Finset
noncomputable section

/-- Convert the sorted deficit estimates to a factorial. -/
theorem path_gaps {s : ℕ} {M : ℝ} (δ : ℕ → ℝ)
    (h : ∀ i ∈ range s, (((i:ℝ)+1)/(4*M))^2 ≤ δ i) :
    ((s.factorial : ℝ)/(4*M)^s)^2 ≤ ∏ i ∈ range s, δ i := by
  have e : (∏ i ∈ range s, ((i:ℝ)+1)) = s.factorial := by
    exact_mod_cast prod_range_add_one_eq_factorial s
  apply le_trans _ (prod_le_prod₀ (fun _ _ => sq_nonneg _) h)
  rw [prod_pow,prod_div_distrib,e,prod_const,card_range]

/-- An order sampled in proportion to eligible degree is absolutely
continuous with respect to the uniform order. This bounds the mass
ratio for each possible trajectory, with the seed already chosen. -/
theorem order_price {s : ℕ} {M : ℝ} (δ d u v : ℕ → ℝ)
    (hδ : ∀ i ∈ range s, 0 ≤ δ i)
    (hd : ∀ i ∈ range s, 0 < d i)
    (hv : ∀ i ∈ range s, 0 ≤ v i)
    (hs : ∀ i ∈ range s, δ i/(4*d i)*v i ≤ u i)
    (hgap : ((s.factorial : ℝ)/(4*M)^s)^2 ≤ ∏ i ∈ range s, δ i) :
    ((s.factorial : ℝ)/(4*M)^s)^2 / (4^s * ∏ i ∈ range s, d i) *
      (∏ i ∈ range s, v i) ≤ ∏ i ∈ range s, u i := by
  have step := prod_le_prod₀ (s:=range s) (f:=fun i => δ i/(4*d i)*v i)
    (fun i hi => mul_nonneg (div_nonneg (hδ i hi)
      (mul_nonneg (by norm_num) (hd i hi).le)) (hv i hi)) hs
  rw [prod_mul_distrib,prod_div_distrib,prod_mul_distrib,prod_const,card_range] at step
  apply le_trans _ step
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hgap (mul_nonneg (by positivity)
      (prod_nonneg (fun i hi => (hd i hi).le)))) (prod_nonneg hv)

theorem choice {D r δ d : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hw : 0 < D) (h : r*δ/4 ≤ D) :
    δ/(4*d)*(d/D) ≤ 1/r := by
  field_simp
  linarith

/-- Sum over all possible paths of the auxiliary order generator. -/
theorem compare_orders {I : Type*} (P : Finset I) (u v : I → ℝ) (z : ℝ)
    (hv : ∑ i ∈ P, v i = 1) (h : ∀ i ∈ P, z*v i ≤ u i) :
    z ≤ ∑ i ∈ P, u i := by
  have h' := sum_le_sum h
  rwa [← mul_sum,hv,mul_one] at h'

end
end Leiden.Modularity
