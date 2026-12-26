module

public import Leiden.Certificate

@[expose] public section

/-! Limiting scale, padding mixture and numerical slack for the fixed
degree example. The comparisons are exact rational calculations. -/
namespace Leiden.Modularity
noncomputable section

def sigma : ℝ := 21*20000-1+2250+4*120
def rho : ℝ := 21*20000-1+2250
def mu : ℝ := sigma*(rho-500*120)/(2250-(401/100)*120)

theorem fixed_scale :
    0 < mu ∧
    base sigma rho 2250 500 120 mu = 120/100 ∧
    24/10 < 500*(sigma+500*120)/mu ∧ 500*(sigma+500*120)/mu < 28/10 ∧
    24/10 < 500*rho/mu ∧ 500*rho/mu < 28/10 ∧
    45/10 < 500*(sigma+rho-500*120)/mu := by
  norm_num [base,sigma,rho,mu]

theorem fixed_padding :
    let w := (mu-sigma-rho-500*120)/((500-4)*120)
    38*(38-1)+1 < w ∧ w < 39*(39-1)+1 ∧
    1 < (35*(35-1)+1)*(24/10)/(500:ℝ) := by
  norm_num [mu,sigma,rho]

theorem bounded_exponent (r θ : ℝ) :
    Real.exp (-15*r) / Real.exp (-(12*r)*(3/2+θ)) =
      Real.exp (r*(3+12*θ)) := by
  rw [← Real.exp_sub]
  congr 1
  ring

end
end Leiden.Modularity
