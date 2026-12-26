module

public import Leiden.Labels

@[expose] public section

namespace Leiden
noncomputable section
open Finset

/-- For the fixed labelled graph, any finite expectation represented
by a tail dominating the explicit entry-and-survival event obeys the
central-binomial bound. No assumption of a positive escape rate is needed. -/
theorem expected_iterations {V Ω : Type*} [DecidableEq V]
    {Ω₀ : Finset Ω} {p : Ω → ℝ} {C S : Finset V}
    {trace : Ω → Finset (Finset V)} {r : ℝ} {k : ℕ}
    (hr : 1 ≤ r) (hk : 20 ≤ k) (hc : #C = 2*k)
    (hp : ∀ w ∈ Ω₀, 0 ≤ p w) (ht : ∑ w ∈ Ω₀, p w = 1)
    (hn : ∀ w ∈ Ω₀, Nested C (trace w))
    (hs : Relabel Ω₀ p C r k 1 trace S)
    {tail : ℕ → ℝ} {mean : ℝ} (hmean : HasSum tail mean)
    (hdom : ∀ j, stall k 1 j (observed Ω₀ p C r k 1 trace S) ≤ tail j) :
    ((2*k).choose k : ℝ)/98304 ≤ mean := by
  have he := escape_bound hr (by omega) hc hp ht hn
  rw [← double_count hc hs] at he
  have hb : (2:ℝ) ≤ (2*k).choose k := by
    have hl := Nat.choose_le_middle 1 (2*k)
    rw [Nat.choose_one_right,show 2*k/2 = k by omega] at hl
    exact_mod_cast (show 2 ≤ (2*k).choose k by omega)
  let b : ℝ := (2*k).choose k
  change (2:ℝ) ≤ b at hb
  have bp : 0 < b := by linarith
  have hq : 0 ≤ 1-2/b := sub_nonneg.mpr ((div_le_iff₀ bp).mpr (by linarith))
  have hq' : 1-2/b < 1 := sub_lt_self _ (by positivity)
  have hx := (hasSum_geometric_of_lt_one hq hq').mul_left (1/49152:ℝ)
  have ha := entry_bound hk (h:=1) (by omega) (by omega)
  have hl : (1/49152:ℝ)*(1-(1-2/b))⁻¹ ≤ mean := by
    apply hasSum_le _ hx hmean
    intro j
    apply le_trans _ (hdom j)
    unfold stall
    exact mul_le_mul ha (pow_le_pow_left₀ hq (sub_le_sub_left he _) _)
      (pow_nonneg hq j) (by linarith)
  have eq : (1/49152:ℝ)*(1-(1-2/b))⁻¹ = b/98304 := by
    rw [sub_sub_cancel,inv_div]
    ring
  rw [eq] at hl
  exact hl

end
end Leiden
