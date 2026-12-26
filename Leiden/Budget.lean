module

public import Leiden.Bounded
public import Leiden.Exposure

@[expose] public section

/-! Degree interpolation. Scores in H units. In the second construction
q = k neighbors on the hub side. The gap is tuned in single edges. -/
namespace Leiden.Modularity.Budget
open Finset Real
noncomputable section

theorem expander_cell {K h e m cut : ℝ} (hk : 0 ≤ K) (he : 0 ≤ e)
    (hh : h ≤ K*m + e) (hcl : K*e/2 ≤ cut)
    (hex : K^2*m/256 - 43*K*e ≤ cut) :
    K*h ≤ 25000*cut := by
  nlinarith only [mul_le_mul_of_nonneg_left hh hk,hcl,hex,mul_nonneg hk he]

theorem majority {g ref k h e cut lost : ℝ} (hk : 1000000 ≤ k)
    (hh : 0 ≤ h) (he : 0 ≤ e) (hc : k*h ≤ 25000*cut)
    (hl : lost ≤ k*h/1000000 + e/10)
    (hg : g ≤ ref - cut - (2*e-2*h) + lost) :
    g ≤ ref - k*h/30000 - 3*e/2 := by nlinarith

def gap (S B J d t M q : ℝ) := J-q*t-S*(B-d*t)/M

theorem formula (S B J d t M q x : ℝ) :
    gain J (q*(t-x)) (S+d*x) (S+d*t) B M =
      gap S B J d t M q + x*(q-d*(S+B-d*t)/M) - (d*x)^2/M := by
  unfold gain gap
  ring

/-- A single cross edge changes both volumes by one, and total volume
by two. This is the exact error relative to a unit increase. -/
theorem one_edge (S B J d t M q : ℝ) (hm : 0 < M) :
    gap (S+1) (B+1) (J+1) d t (M+2) q - gap S B J d t M q =
      1-((S+B-d*t+1)*M-2*S*(B-d*t))/(M*(M+2)) := by
  unfold gap
  field_simp
  ring

theorem fine_tuning {S B J d t M q : ℝ} (hm : 0 < M) (hs : 0 ≤ S)
    (hb : d*t ≤ B) (hs' : 3*S ≤ M) (hb' : 3*B ≤ M) (hv : 0 ≤ d*t) :
    let change := gap (S+1) (B+1) (J+1) d t (M+2) q - gap S B J d t M q
    0 < change ∧ change ≤ 1 := by
  dsimp
  rw [one_edge S B J d t M q hm]
  have hp : 0 < M*(M+2) := by positivity
  constructor
  · rw [sub_pos,div_lt_iff₀ hp]
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hb)]
  · rw [sub_le_self_iff,le_div_iff₀ hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ M-2*S by linarith)]

theorem only_shape {S B J d t M k x : ℝ} (hm : 0 < M) (hx : 0 ≤ x)
    (hf : 14/10*k ≤ d*(S+B-d*t)/M) :
    gain J (k*(t-x)) (S+d*x) (S+d*t) B M ≤
      gap S B J d t M k - 2*k*x/5 := by
  rw [formula]
  linarith [mul_le_mul_of_nonneg_left hf hx,div_nonneg (sq_nonneg (d*x)) hm.le]

/-- h omitted hubs can shelter at most e*k*h tips. -/
theorem stays {k g x e h stay : ℝ} (hk : 0 < k) (hg : 0 < g)
    (hx : 0 ≤ x) (hh : 0 ≤ h) (he : 1 ≤ e*k)
    (hm : 2*k*x/5+k*h/30000 ≤ 2*g*k/100000000)
    (hc : e*k*g ≤ stay+x+e*k*h) :
    99*(e*k*g) ≤ 100*stay := by
  have hs : 2*x/5+h/30000 ≤ 2*g/100000000 := by
    apply le_of_mul_le_mul_left _ hk
    linarith
  have ha : h ≤ g/1000 := by linarith
  have hb : x ≤ g/1000 := by linarith
  linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ e*k by linarith),
    mul_le_mul_of_nonneg_right he hg.le]

/-- Useful means the hub mass a in this cell dominates the tip mass b,
and the modularity score seen by a tip is at least a / 16. -/
def useful {I : Type*} (F : Finset I) (a b loss : I → ℝ) :=
  F.filter fun i => b i ≤ a i ∧ loss i ≤ 15*a i/16

theorem useful_mass {I : Type*} (F : Finset I) (a b loss : I → ℝ) {k : ℝ}
    (ha : ∑ i ∈ F, a i = k) (hb : ∑ i ∈ F, b i ≤ k/1000)
    (hl : ∑ i ∈ F, loss i ≤ 4*k/5)
    (hn : ∀ i ∈ F, 0 ≤ b i) (hp : ∀ i ∈ F, 0 ≤ loss i) :
    7*k/50 ≤ ∑ i ∈ useful F a b loss, a i := by
  classical
  have h : ∀ i ∈ F, a i ≤
      (if b i ≤ a i ∧ loss i ≤ 15*a i/16 then a i else 0)+b i+16/15*loss i := by
    intro i hi
    split
    · linarith [hn i hi,hp i hi]
    · next h =>
      push Not at h
      by_cases h' : b i ≤ a i
      · linarith [h h',hn i hi]
      · linarith [hp i hi]
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter] at hh
  have ht := sum_nonneg hn
  unfold useful
  linarith

theorem local_price {a b loss β u : ℝ} (hb : b ≤ a) (hl : loss ≤ 15*a/16)
    (hu : u ≤ a+b) (ht : 0 ≤ β) :
    exp (β*u) ≤ exp (β*(a-loss))^32 := by
  rw [← exp_natCast_mul,exp_le_exp]
  push_cast
  nlinarith

theorem two_prices {K β : ℝ} (hk : 0 ≤ K) (ht : 0 ≤ β) :
    (K+β)/256 ≤ max (K/128) (β/16) ∧
    (β/16 < K/128 → (K+β)/256 ≤ K/2) := by
  constructor
  · linarith [le_max_left (K/128) (β/16), le_max_right (K/128) (β/16)]
  · intro h; linarith

end
end Leiden.Modularity.Budget
