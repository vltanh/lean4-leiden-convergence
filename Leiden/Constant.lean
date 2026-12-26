module

public import Leiden.Delay

@[expose] public section
namespace Leiden.Constant
open Real Finset
noncomputable section

theorem edge_price {s u v M : ℝ} (hm : 0 < M) (hs : 0 ≤ s)
    (hu : v ≤ u) (hl : 2*s < M) :
    s*(u-v)/M ≤ (s+1)*(u+1-v)/(M+2) := by
  rw [div_le_div_iff₀ hm (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hu),
    mul_nonneg hs hm.le]

theorem rounding {a h j cost seed err : ℝ} (ha : 400 ≤ a) (hh : 0 ≤ h)
    (hj : 0 ≤ j) (hc : a*h/2 ≤ cost) (hs : 2*j-2*h ≤ seed)
    (he : err ≤ 21*a*h/100+19/100*(122*a*h/100+3*j)) :
    a*h/25+7*j/5 ≤ cost+seed-err := by nlinarith

theorem only_move {a h j x q g phi : ℝ} (ha : 400 ≤ a) (hq : 2 ≤ q)
    (hh : h = 0 ∨ 1 ≤ h) (hj : j = 0 ∨ 1 ≤ j) (hx : x = 0 ∨ 1 ≤ x)
    (hp : phi ≤ 1) (hg : g ≤ phi-q*x/2-a*h/25-7*j/5) (pos : 0 < g) :
    h = 0 ∧ j = 0 ∧ x = 0 := by
  rcases hh with hh|hh <;> rcases hj with hj|hj <;> rcases hx with hx|hx
  · exact ⟨hh, hj, hx⟩
  all_goals nlinarith

/-- An exponential tangent at a q/j, valid also for j = 0 via
the score-sum hypothesis. -/
theorem attraction {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    {q a β c : ℝ} (hb : 0 ≤ β) (hc : c ≤ 1) (hc' : c ≤ β*a)
    (hk : (S.card:ℝ) ≤ q) (hg : a*q ≤ ∑ i ∈ S, g i) :
    c*q*exp (β*a) ≤ ∑ i ∈ S, exp (β*g i) := by
  have e (i : ι) (_ : i ∈ S) :
      (1 + β * g i - β*a) * exp (β*a) ≤ exp (β*g i) := by
    rw [← le_div_iff₀ (exp_pos _), ← exp_sub]
    linarith [add_one_le_exp (β*g i - β*a)]
  apply le_trans _ (sum_le_sum e)
  rw [← sum_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left hg hb,
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) S.card),
    mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr hk)]

/-- Probability that every visit was a stay, even with unrelated
conditional subtrees after different histories. -/
theorem all_stay {p : ℝ} {n : ℕ} (t : Leiden.Modularity.Trials p n)
    (hp : 0 ≤ p) (k : ℕ) (hk : n ≤ k) :
    t.tail k ≤ if n = k then p^n else 0 := by
  induction t generalizing k with
  | done =>
    simp [Leiden.Modularity.Trials.tail, Leiden.Modularity.Trials.avg, eq_comm]
  | @visit n q lo hi hq no yes a b =>
    cases k with
    | zero => omega
    | succ k =>
      have h1 := a (k+1) (by omega)
      rw [ite_eq_right (by omega : n ≠ k+1)] at h1
      have h2 := b k (by omega)
      have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hi))
        (mul_le_mul_of_nonneg_left h2 lo)
      simp only [Leiden.Modularity.Trials.tail, Leiden.Modularity.Trials.avg,
        Nat.succ_le_succ_iff, Nat.succ.injEq, mul_zero, zero_add] at h3 ⊢
      apply h3.trans
      split
      · rw [pow_succ']
        exact mul_le_mul_of_nonneg_right hq (by positivity)
      · simp

end
end Leiden.Constant
