module

public import Leiden.Dyadic
public import Leiden.Mask
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! A finite experiment with independent marks and arbitrary overlapping
sets of centers. A successful attempt must have few marks in some set. -/
namespace Leiden.FiniteWait
open Finset Real Mask
noncomputable section

/-- The mass of any event covered by the lower tails of the mark counts. -/
theorem cover {I U : Finset ℕ} {P : ℕ → Finset ℕ} {b : ℝ}
    (hb : 0 ≤ b) (sub : ∀ i ∈ I, P i ⊆ U)
    (pack : ∀ i ∈ I, b ≤ 50 * (P i).card)
    (bad : Finset ℕ → Bool)
    (few : ∀ S ⊆ U, bad S = true → ∃ i ∈ I, ((S ∩ P i).card : ℝ) < b/10000) :
    (∑ S ∈ U.powerset, if bad S then mass U S else 0) ≤
      I.card * exp (-(9*b/40000)) := by
  calc
    _ ≤ ∑ S ∈ U.powerset, ∑ i ∈ I, mass U S * price (P i) b S := by
      refine sum_le_sum fun S hS => ?_
      have h (i : ℕ) (_ : i ∈ I) : 0 ≤ mass U S * price (P i) b S := by
        unfold mass price
        positivity
      split
      · next yes =>
        obtain ⟨i,hi,hfew⟩ := few S (mem_powerset.mp hS) yes
        exact (le_mul_of_one_le_right (nonneg U S) (markov hfew)).trans (single_le_sum h hi)
      · exact sum_nonneg h
    _ ≤ _ := by
      rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun i hi => estimate (sub i hi) hb (pack i hi)

/-- A common horizon for any event rate below the indicated exponential.
Each entry trial gets two opportunities to contract. -/
theorem horizon {n : ℝ} (hn : 0 < n) :
    ∃ t : ℕ, ∀ (r β : ℝ) (m B : ℕ) (p : ℕ → ℝ),
      r ≤ exp (-(153*n/10^18)) → 20 ≤ β → m ≤ n → (B : ℝ) ≤ n/10^29 →
      (∀ j < m, p j ≤ 1/128) →
      exp (13*n/10^17) <
        (∏ j ∈ range m, Dyadic.cost (p j) β) *
        ((1/2 : ℝ)^B * ∑ j ∈ range (t+1), (1-r)^j) := by
  let q := exp (-(153*n/10^18))
  let c := exp (-(2*n/10^17))
  have hq : 0 ≤ 1-q := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have h := hasSum_geometric_of_lt_one hq (sub_lt_self _ (show 0 < q from exp_pos _))
  have lim : exp (13*n/10^17) < c*(1-(1-q))⁻¹ := by
    unfold c q
    rw [sub_sub_cancel, ← div_eq_mul_inv, ← exp_sub, exp_lt_exp]
    linarith
  obtain ⟨t,ht⟩ := ((h.mul_left c).tendsto_sum_nat.eventually_const_lt lim).exists
  refine ⟨t, ?_⟩
  intro r β m B p hr hβ hm hB hp
  have pair (j) (hj : j ∈ range m) : exp (-(15/10^18)) ≤ Dyadic.cost (p j) β := by
    apply Dyadic.pair_contraction
    have hj' := hp j (mem_range.mp hj)
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr hj')]
  have coin : exp (-1) ≤ 1/2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) exp_one_gt_two.le
  have entry : c ≤ (∏ j ∈ range m, Dyadic.cost (p j) β) * (1/2 : ℝ)^B := by
    have pairs := prod_le_prod₀ (fun _ _ => (exp_pos _).le) pair
    apply le_trans _ (mul_le_mul pairs (pow_le_pow_left₀ (exp_pos _).le coin B)
      (by positivity) ((by positivity : (0:ℝ) ≤ ∏ _j ∈ range m, exp (-(15/10^18))).trans pairs))
    rw [prod_const, card_range, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
    unfold c
    rw [exp_le_exp]
    linarith
  rw [← mul_assoc]
  apply ht.trans_le
  rw [← mul_sum]
  refine mul_le_mul entry ?_ (sum_nonneg fun _ _ => pow_nonneg hq _) ((exp_pos _).le.trans entry)
  apply le_trans _ (sum_le_sum (s := range (t+1))
    (fun j _ => pow_le_pow_left₀ hq (sub_le_sub_left hr 1) j))
  rw [sum_range_succ]
  exact le_add_of_nonneg_right (pow_nonneg hq _)

end
end Leiden.FiniteWait
