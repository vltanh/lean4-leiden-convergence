module

public import Leiden.Bounded

@[expose] public section

/-! Finite adaptive experiments. q is the conditional probability of a
stay at the next marked visit. A skipped visit has q = 0. The two
subtrees may be unrelated, with different conditional laws. -/
namespace Leiden.Modularity
noncomputable section
open Real

inductive Trials (p : ℝ) : ℕ → Type where
  | done : Trials p 0
  | visit {n} (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) (cap : q ≤ p)
      (no yes : Trials p n) : Trials p (n+1)

variable {p : ℝ} {n : ℕ}

def Trials.avg {p : ℝ} : {n : ℕ} → Trials p n → (ℕ → ℝ) → ℝ
  | _, .done, f => f 0
  | _, .visit q _ _ _ no yes, f =>
      (1-q)*no.avg f + q*yes.avg (fun i => f (i+1))

theorem Trials.mono (t : Trials p n) {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) :
    t.avg f ≤ t.avg g := by
  induction t generalizing f g with
  | done => exact h 0
  | visit q lo hi _ _ _ a b =>
    exact add_le_add (mul_le_mul_of_nonneg_left (a h) (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left (b (fun i => h (i+1))) lo)

def cap (x : ℝ) := 1/(1+x^2)

theorem one_step {x q : ℝ} (hx : 1 ≤ x) (hq : q ≤ cap x) :
    1-q+q*(3*x) ≤ 11/5 := by
  unfold cap at hq
  rw [le_div_iff₀ (by positivity : 0 < 1+x^2)] at hq
  apply le_of_mul_le_mul_right _ (show 0 < 1+x^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hq (show 0 ≤ 3*x-1 by linarith),
    sq_nonneg (4*x-5), show (0:ℝ) < 1 by norm_num]

theorem moment {x : ℝ} (hx : 1 ≤ x) (t : Trials (cap x) n)
    (r : ℝ) (hr : 0 ≤ r) :
    t.avg (fun i => r*(3*x)^i) ≤ r*(11/5)^n := by
  have xp : 0 < x := by linarith
  induction t generalizing r with
  | done => simp [Trials.avg]
  | @visit n q lo hi hq no yes a b =>
    simp only [Trials.avg, pow_succ]
    have e (i : ℕ) : r*((3*x)^i*(3*x)) = (r*(3*x))*(3*x)^i := by ring
    simp_rw [e]
    apply (add_le_add (mul_le_mul_of_nonneg_left (a r hr) (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left (b (r*(3*x)) (by positivity)) lo)).trans
    linarith only [mul_le_mul_of_nonneg_right (one_step hx hq)
      (show 0 ≤ r*(11/5:ℝ)^n by positivity)]

def Trials.tail (t : Trials p n) (k : ℕ) := t.avg (fun i => if k ≤ i then 1 else 0)

theorem tail_bound {x : ℝ} (hx : 1 ≤ x) (t : Trials (cap x) n) (k : ℕ) :
    t.tail k ≤ (11/5)^n/(3*x)^k := by
  have h : 1 ≤ 3*x := by linarith
  have hx' : 0 < x := by linarith
  rw [div_eq_inv_mul]
  refine le_trans (t.mono ?_) (moment hx t ((3*x)^k)⁻¹ (by positivity))
  intro i
  split
  · next hi =>
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity : 0 < (3*x)^k),one_mul]
    exact pow_le_pow_right₀ h hi
  · positivity

theorem cap_from_attraction {b g thetaInv : ℝ} (hl : 0 ≤ thetaInv) (hg : 1/4 ≤ g)
    (hb : b ≤ 1/(1+exp (thetaInv*g))) : b ≤ cap (exp (thetaInv/8)) := by
  apply hb.trans
  unfold cap
  apply one_div_le_one_div_of_le (by positivity)
  rw [← exp_natCast_mul]
  apply add_le_add le_rfl
  apply exp_le_exp.mpr
  push_cast
  nlinarith

theorem three_hubs {k : ℕ} {thetaInv : ℝ} (hl : 0 ≤ thetaInv)
    (t : Trials (cap (exp (thetaInv/6))) (4*k)) :
    t.tail (3*k) ≤ (7/8)^k * exp (-(k:ℝ)*thetaInv/2) := by
  apply (tail_bound (one_le_exp hl6) t (3*k)).trans
  rw [mul_pow, pow_mul, pow_mul, ← div_div, ← div_pow]
  rw [div_eq_mul_inv, ← exp_natCast_mul, ← exp_neg]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact pow_le_pow_left₀ (by positivity) (by norm_num) k
  · apply exp_le_exp.mpr
    push_cast
    exact le_of_eq (by ring)
  where hl6 : 0 ≤ thetaInv/6 := by positivity

theorem bounded_tail {k : ℕ} {thetaInv : ℝ} (hl : 0 ≤ thetaInv)
    (t : Trials (cap (exp (thetaInv/8))) (10*k)) :
    t.tail (9*k) ≤ exp (-(k:ℝ)*(3/2+thetaInv)) := by
  apply (tail_bound (one_le_exp (by positivity)) t (9*k)).trans
  rw [mul_pow, pow_mul, pow_mul, ← div_div, ← div_pow]
  rw [div_eq_mul_inv, ← exp_natCast_mul, ← exp_neg]
  have ha : ((11/5:ℝ)^10 / 3^9) ≤ exp (-(3/2)) := by
    have hl' : (7/10:ℝ) ≤ exp (-(3/10)) := by
      linarith [add_one_le_exp (-(3/10))]
    convert le_trans (by norm_num : ((11/5:ℝ)^10 / 3^9) ≤ (7/10)^5)
      (pow_le_pow_left₀ (by norm_num) hl' 5) using 1
    rw [← exp_natCast_mul]
    norm_num
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha k)
    (by positivity : 0 ≤ exp (-((↑(9*k) : ℝ)*(thetaInv/8))))).trans
  rw [← exp_natCast_mul, ← exp_add,exp_le_exp]
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hl]

end
end Leiden.Modularity
