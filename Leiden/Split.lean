module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
C has a clique S and independent vertices T adjacent to all of S.
D is a clique with p vertices complete to S and q anticomplete to S.
There are no T-D edges. All scores are in units of 1-γ.
-/
namespace Leiden.Split
noncomputable section
open Finset

def cut (r s t u x : ℝ) : ℝ :=
  u*(s-u) + u*(t-x) + (s-u)*x - r*x*(t-x)

def gain (r s t p q u x : ℝ) : ℝ :=
  u*(p-r*q) - r*x*(p+q) - cut r s t u x

def reverseGain (r s t p q y z : ℝ) : ℝ :=
  y*(s-r*t) - r*z*(s+t) - (y+z)*(p+q-y-z)

/-- Each side of the T cut is adjacent to every S vertex on the other
side. The two linear terms in u form a nonnegative interpolant. -/
theorem eligible {r s t u x : ℝ} (hr : 0 ≤ r) (hst : r*t ≤ s)
    (hu : 0 ≤ u) (hus : u ≤ s) (hx : 0 ≤ x) (hxt : x ≤ t) :
    0 ≤ cut r s t u x := by
  have h₀ : 0 ≤ s := hu.trans hus
  by_cases hs : s = 0
  · have hu' : u = 0 := by linarith
    have hrt : r*t = 0 := by nlinarith [mul_nonneg hr (hx.trans hxt)]
    unfold cut
    nlinarith [mul_nonneg hr (sq_nonneg x),congrArg (fun z : ℝ => z*x) hrt,
      show u = 0 from hu',congrArg (fun z : ℝ => z*x) hs]
  have sp : 0 < s := lt_of_le_of_ne h₀ (Ne.symm hs)
  have h₁ : 0 ≤ s - r*(t-x) := by nlinarith
  have h₂ : 0 ≤ s - r*x := by nlinarith
  apply nonneg_of_mul_nonneg_right _ sp
  unfold cut
  linarith only [mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hus)) h₀,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hus) hx) h₁,
    mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hxt)) h₂]

/-- Bound the reverse gain by comparing the two possible endpoints in z. -/
theorem safe_reverse {r s t p q y z : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hq : s ≤ q) (hfull : p*(s-r*t) ≤ r*q*(s+t))
    (hy : 0 ≤ y) (hyp : y ≤ p) (hz : 0 ≤ z) (hzq : z ≤ q) :
    reverseGain r s t p q y z ≤ 0 := by
  have ht₁ := mul_nonneg hr ht
  have hh : 0 ≤ r*(s+t) := mul_nonneg hr (add_nonneg hs ht)
  have hb : 0 ≤ q-(s-r*t) := by linarith
  have hbase : y*(s-r*t) ≤ r*q*(s+t) := by
    by_cases h : 0 ≤ s-r*t
    · exact (mul_le_mul_of_nonneg_right hyp h).trans hfull
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hy (le_of_not_ge h),
        mul_nonneg (hs.trans hq) hh]
  unfold reverseGain
  have hm := mul_nonneg (add_nonneg hy hz) (sub_nonneg.mpr hyp)
  have hn := mul_nonneg hz (sub_nonneg.mpr hzq)
  by_cases h : y ≤ r*(s+t)
  · nlinarith [mul_nonneg hy hb, mul_le_mul_of_nonneg_right h hz]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hzq)]

theorem whole (r s t p q : ℝ) :
    gain r s t p q s 0 = s*(p-r*q-t) := by unfold gain cut; ring

theorem expand (r s t p q u x : ℝ) :
    gain r s t p q u x =
      u*(p-r*q-t-s+u)+x*(2*u-s-r*(p+q-t)-r*x) := by
  unfold gain cut
  ring

theorem shape {r s t p q u x h : ℝ} (hr : 0 ≤ r) (hs : 0 < s)
    (hh : 0 ≤ h) (hd : p-r*q-t ≤ h) (hlarge : 4*s ≤ r*(p+q-t))
    (hu : 0 ≤ u) (hus : u ≤ s) (hx : 0 ≤ x) (hg : 0 < gain r s t p q u x) :
    s-u < h ∧ 3*x < h := by
  rw [expand] at hg
  have he : 2*u-s-r*(p+q-t)-r*x ≤ -3*s := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_left he hx
  constructor
  · by_contra! h
    have h₂ : p-r*q-t-s+u ≤ 0 := by linarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hu h₂]
  · have h₂ := mul_le_mul_of_nonneg_left
      (show p-r*q-t-s+u ≤ h by linarith) hu
    apply lt_of_mul_lt_mul_left _ hs.le
    nlinarith [mul_le_mul_of_nonneg_right hus hh]

/-- If u S and x T vertices are in a candidate move and outsiders are
grouped by first-level blocks, each mixed outsider block uses a seed. -/
theorem leakage {r s u x h m : ℝ} (hr : 0 < r)
    (hsmall : 64*(1+r)*h ≤ s) (hh : 0 ≤ h)
    (hu : s-u < h) (hx : 3*x < h)
    (hm : r*m ≤ r*x+(1+r)*(s-u)) : 32*r*m ≤ s := by
  nlinarith [mul_lt_mul_of_pos_left hx hr,
    mul_lt_mul_of_pos_left hu (show 0 < 1+r by linarith)]

/-- A block can gain an independent vertex only when that vertex has
nonnegative interaction. Adding an S vertex preserves this invariant. -/
theorem attach_T {r u x : ℝ} (h : 0 ≤ u-r*x) :
    r*(x+1) ≤ u+r := by linarith

theorem attach_S {r u x : ℝ} (h : r*x ≤ u+r) :
    r*x ≤ (u+1)+r := by linarith

theorem aggregate_leak {ι : Type*} (F : Finset ι) (a b : ι → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (ha : ∀ i ∈ F, 1 ≤ a i)
    (hb : ∀ i ∈ F, r*b i ≤ a i+r) :
    r * (∑ i ∈ F, b i) ≤ (1+r)*(∑ i ∈ F, a i) := by
  rw [mul_sum,mul_sum]
  exact sum_le_sum (fun i hi => by nlinarith [ha i hi,hb i hi])

/-- All three score differences in the first queue have positive drift. -/
theorem drift {r s t p q h : ℝ} (hr : 0 < r)
    (ht : 0 ≤ t) (hrt : r*t ≤ s/2) (hd : p-r*q-t ≤ h)
    (hh : h ≤ s/2) (hq : 4*s ≤ q) (hp : 0 ≤ p) :
    s/2 ≤ s-r*t ∧ s/2 ≤ s+t-(p-r*q) ∧ 3*s ≤ p+q-(s-r*t) := by
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith

end
end Leiden.Split
