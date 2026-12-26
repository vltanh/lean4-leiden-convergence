module

public import Leiden.Landscape
public import Leiden.Waiting

@[expose] public section

/-! A finite coupling. The children are all outcomes of the visit
(including its random visitor). A leaf contains an arbitrary partition
of block indices, or no proposed high community. -/
namespace Leiden.Typical
open Finset Leiden.Landscape
noncomputable section

/-- Lower bound obtained by summing successful visitor-target pairs,
with w denoting the sum of the common local weights. -/
theorem local_mass {w x : ℝ} (hx : 0 < x) (hw : 3*x/10 ≤ w) :
    1/200 ≤ (2/5)*(3/20)/(201/100)* (w/(w+101*x/100)) := by
  have hp : 0 < w := by linarith
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

structure Leaf (s : ℕ) where
  blocks : Finset ℕ
  chosen : Finset ℕ
  red : ℕ → ℕ
  blue : ℕ → ℕ
  progress : s ≤ ∑ i ∈ blocks, score (red i) (blue i)

def errors {s : ℕ} (l : Leaf s) :=
  (∑ i ∈ l.blocks ∩ l.chosen, l.blue i) + ∑ i ∈ l.blocks \ l.chosen, l.red i

/-- A stopped tree may drop an exceptional branch entirely. The bound
is on high outcomes outside the exceptional event. -/
inductive Run : ℕ → ℕ → Type where
  | finish {s} (leaf : Leaf s) : Run 0 s
  | stop {n s} : Run n s
  | step {n s} (k : ℕ) (w : Fin k → ℝ) (b : Fin k → ℕ)
      (pos : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
      (ok : ∀ i, b i ≤ 1)
      (good : 1/200 ≤ ∑ i, w i * (b i : ℝ))
      (children : ∀ i, Run n (s + b i)) : Run (n+1) s

def risk (a : ℕ) : {n s : ℕ} → Run n s → ℝ
  | _, _, .stop => 0
  | _, _, .finish l => if errors l ≤ a then 1 else 0
  | _, _, .step _ w _ _ _ _ _ c => ∑ i, w i * risk a (c i)

theorem contraction {k : ℕ} {w : Fin k → ℝ} {b : Fin k → ℕ}
    (mass : ∑ i, w i = 1) (ok : ∀ i, b i ≤ 1)
    (good : 1/200 ≤ ∑ i, w i * (b i : ℝ)) :
    ∑ i, w i * (1/2:ℝ) ^ b i ≤ 399/400 := by
  have h (i : Fin k) : w i * (1/2:ℝ)^b i = w i - w i * (b i : ℝ)/2 := by
    have hi := ok i
    rcases Nat.eq_zero_or_pos (b i) with h|h
    · simp [h]
    · rw [show b i = 1 by omega]
      push_cast
      ring
  simp_rw [h]
  simp_rw [div_eq_mul_inv]
  rw [sum_sub_distrib, mass, ← sum_mul]
  linarith

theorem high_union {n s : ℕ} (t : Run n s) (a : ℕ) :
    risk a t ≤ 2^(3*a) * (1/2:ℝ)^s * (399/400)^n := by
  induction t with
  | @finish s l =>
    simp only [risk, pow_zero, mul_one]
    split
    · next h =>
      have e := l.progress.trans (union_obstruction l.blocks l.chosen l.red l.blue)
      have hs : s ≤ 3*a := e.trans (Nat.mul_le_mul_left 3 h)
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) hs
    · positivity
  | stop => simp only [risk]; positivity
  | @step n s k w b pos mass ok good c ih =>
    simp only [risk]
    apply (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (ih i) (pos i))).trans
    have hh (i : Fin k) :
        w i * (2^(3*a) * (1/2:ℝ)^(s+b i) * (399/400)^n) =
        (w i * (1/2:ℝ)^(b i)) * (2^(3*a)*(1/2:ℝ)^s*(399/400)^n) := by
      rw [pow_add]
      ring
    simp_rw [hh]
    rw [← sum_mul, pow_succ]
    apply (mul_le_mul_of_nonneg_right (contraction mass ok good) (by positivity :
      0 ≤ 2^(3*a)*(1/2:ℝ)^s*(399/400)^n)).trans
    exact le_of_eq (by ring)

theorem exponential {n a N : ℕ} (t : Run n 0)
    (h : 3*(a:ℝ) + N/100000 ≤ n/400) :
    risk a t ≤ Real.exp (-(N:ℝ)/100000) := by
  apply (high_union t a).trans
  rw [pow_zero, mul_one]
  have h1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2 : (399/400:ℝ) ≤ Real.exp (-(1/400)) := by
    linarith [Real.add_one_le_exp (-(1/400))]
  apply (mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 (3*a))
    (pow_le_pow_left₀ (by norm_num) h2 n) (by positivity) (by positivity)).trans
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith
end
end Leiden.Typical
