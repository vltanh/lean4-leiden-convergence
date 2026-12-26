module

public import Leiden.Split
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! A seven-vertex example with s=2, t=1, p=3, q=1.
The source is a 3-clique. Here x = exp((1-γ)/θ). -/
namespace Leiden.Seven
noncomputable section
open Split Real

theorem unique_forward {u t : ℕ} (hu : u ≤ 2) (ht : t ≤ 1) :
    0 < gain 1 2 1 3 1 u t ↔ u = 2 ∧ t = 0 := by
  rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> norm_num [gain,cut]

theorem no_reverse {y z : ℕ} (hy : y ≤ 3) (hz : z ≤ 1) :
    reverseGain 1 2 1 3 1 y z ≤ 0 := by
  rcases (show y=0 ∨ y=1 ∨ y=2 ∨ y=3 by omega) with rfl|rfl|rfl|rfl <;>
    rcases (show z=0 ∨ z=1 by omega) with rfl|rfl <;> norm_num [reverseGain]

def a (x : ℝ) := 1/(1+2*x)
def b (x : ℝ) := 1/(1+x^2)
def pairProb (x : ℝ) :=
  (1-a x) * (b x + a x*(1+b x)/2 + (a x)^2)
def rate (x : ℝ) :=
  (2*x^3+11*x^2+12*x+6)/(6*(x^2+1)*(4*x^2+6*x+3))

theorem renewal {x p : ℝ} (hx : 0 < x)
    (he : p = pairProb x / 3 + (a x)^3 * p) : p = rate x := by
  have h : (a x)^3 < 1 := by
    have ha : a x < 1 := by
      unfold a
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have h₀ : 0 ≤ a x := by unfold a; positivity
    nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < (a x)^2+a x+1 by positivity)]
  have hrate : (1-(a x)^3)*rate x = pairProb x / 3 := by
    unfold pairProb a b rate
    field_simp
    ring
  apply mul_left_cancel₀ (sub_ne_zero.mpr h.ne')
  rw [hrate]
  linarith

theorem reciprocal_bound {x : ℝ} (hx : 0 < x) :
    12*x-48 < 1/rate x := by
  unfold rate
  rw [one_div,inv_div,lt_div_iff₀ (by positivity)]
  nlinarith [show 0 < 426*x^2 + 540*x + 306 by positivity]

theorem queue_prefix : (10:ℝ) * 2 * 6 / 5040 = 1/42 := by norm_num

/-- This is the contribution of just the sufficient queue event. -/
theorem cold_example : (148:ℝ)*10^19 < (1/42)*(1/rate (exp 50)) := by
  have h : (2.71828:ℝ)^50 ≤ exp 50 := by
    have hn : (2.71828:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    simpa [← exp_natCast_mul] using pow_le_pow_left₀ (by norm_num) hn 50
  have hc := reciprocal_bound (exp_pos 50)
  have hlo : (148:ℝ)*10^19 < (1/42)*(12*(2.71828:ℝ)^50-48) := by norm_num
  linarith

end
end Leiden.Seven
