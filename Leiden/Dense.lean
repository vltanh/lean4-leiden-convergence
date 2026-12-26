module

public import Leiden.Modularity

@[expose] public section

namespace Leiden.Modularity.Dense
noncomputable section

/-- Limiting gains for the dense construction. The other two classes
are P,R. Units are k²/s_k. -/
def toB (u x : ℝ) :=
  u*(21*80-968) + x*(-21*1320-660) -
  (80*u*(22-u)+696*(u*(1-x)+(22-u)*x)-900*x*(1-x))

def toE (u x : ℝ) :=
  -396*8*u + 1746*8*x -
  (80*u*(22-u)+696*(u*(1-x)+(22-u)*x)-900*x*(1-x))

def fromB (p r : ℝ) :=
  (22*80-1320)*p + (-22*968-660)*r -
  (80*p*(21-p)+1048*(p*(1-r)+(21-p)*r)+1532*r*(1-r))

theorem forward (u x : ℝ) :
    toB u x = u*(16-80*(22-u))+x*(1392*(u-22)-12168-900*x) := by
  unfold toB
  ring

theorem shape {u x : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 22) (hx : 0 ≤ x)
    (hg : 0 < toB u x) : 2179/100 < u ∧ x < 4/100 := by
  rw [forward] at hg
  have h : 12168*x < u*(16-80*(22-u)) := by
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hu'),sq_nonneg x]
  constructor
  · by_contra! he
    nlinarith
  · nlinarith

theorem missed : 2*toB 22 0/2016^2 = 11/63504 := by norm_num [toB]

theorem noExternal {u x : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 22)
    (hx : 0 ≤ x) (hx' : x ≤ 1) : toE u x ≤ 0 := by
  unfold toE
  nlinarith [mul_nonneg hu (sub_nonneg.mpr hu'),
    mul_nonneg hu (sub_nonneg.mpr hx'),sq_nonneg x]

theorem noReverse {p r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 21)
    (hr : 0 ≤ r) (hr' : r ≤ 1) : fromB p r ≤ 0 := by
  unfold fromB
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hp'),
    mul_nonneg hr (sub_nonneg.mpr hr'),mul_nonneg hr (sub_nonneg.mpr hp')]

theorem eligible {u x : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 22)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ 80*u*(22-u)+696*(u*(1-x)+(22-u)*x)-900*x*(1-x) := by
  have h : 0 ≤ u*(1-x)+(22-u)*x-22*x*(1-x) := by
    nlinarith only [mul_nonneg hu (sq_nonneg (1-x)),
      mul_nonneg (sub_nonneg.mpr hu') (sq_nonneg x)]
  nlinarith [mul_nonneg hu (sub_nonneg.mpr hu'),mul_nonneg hx (sub_nonneg.mpr hx')]

theorem survivors {m u x : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 22) (hx : 0 ≤ x)
    (hg : 0 < toB u x) (hc : m ≤ 22-u+x) : m < 1/4 := by
  obtain ⟨h₁,h₂⟩ := shape hu hu' hx hg
  linarith

theorem useful {a b : ℝ} (ha : 1 ≤ a) (hb : 3*b ≤ a) :
    a/6 ≤ (696*a-900*b)/2016 ∧ 80*a+696*b ≤ 2*(696*a-900*b) := by
  constructor <;> linarith

end
end Leiden.Modularity.Dense
