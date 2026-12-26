module

public import Leiden.General
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Exact Newman--Girvan move identities. We count edges once in H = m Q.
M = 2m, and f is a volume divided by M when specified. -/
namespace Leiden.Modularity
open Finset
noncomputable section

def reward {V : Type*} (adj : V → V → ℝ) (d : V → ℝ) (M : ℝ) (i j : V) :=
  adj i j - d i * d j / M

def gain (external cut u y z M : ℝ) := external - cut + u*(y-z-u)/M

section
variable {V : Type*} [DecidableEq V] (adj : V → V → ℝ) (d : V → ℝ)
    (M : ℝ) (A B X : Finset V)
open Leiden.General

omit [DecidableEq V] in
theorem pair_sum :
    interaction (reward adj d M) A B =
    interaction adj A B - (∑ i ∈ A, d i)*(∑ j ∈ B, d j)/M := by
  unfold interaction reward
  simp_rw [div_eq_mul_inv, sum_sub_distrib, ← sum_mul, ← mul_sum]
  rw [← sum_mul]

theorem move (hx : X ⊆ A) :
    delta (reward adj d M) A B X =
    gain (interaction adj X B) (interaction adj X (A \ X))
      (∑ i ∈ X, d i) (∑ i ∈ A, d i) (∑ i ∈ B, d i) M := by
  unfold delta gain
  rw [pair_sum, pair_sum, sum_sdiff_eq_sub hx]
  ring
end

/-- Perturbing the moving volume by at most c costs at most c times
the total parent-volume fraction, including the quadratic term. -/
theorem perturb {u v y z c f M : ℝ} (hm : 0 < M) (hu : 0 ≤ u) (hu' : u ≤ y)
    (hv : 0 ≤ v) (hv' : v ≤ y) (hz : 0 ≤ z) (hc : |u-v| ≤ c)
    (hf : y+z ≤ f*M) :
    u*(y-z-u)/M - v*(y-z-v)/M ≤ c*f := by
  have hs : |y-z-u-v| ≤ y+z := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← sub_div, div_le_iff₀ hm, mul_assoc c,
    show u*(y-z-u)-v*(y-z-v)=(u-v)*(y-z-u-v) by ring]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul hc (hs.trans hf) (abs_nonneg _) ((abs_nonneg _).trans hc)

/-- Rounding each cell to its majority colour. Here e is the total
minority count in the cells, m the smaller rounded shore (in cells).
The first bound is from the cliques and the second from the expander. -/
theorem blowup {K h e m cut : ℝ} (hk : 0 ≤ K)
    (hh : h ≤ K*m + e) (hc : K*e/2 + K^2*m/2 ≤ cut) :
    K*h/2 ≤ cut := by
  nlinarith only [mul_le_mul_of_nonneg_left hh hk,hc]

/-- This sharper estimate for complete links is independent of the
number of exceptions, provided both are minority counts. -/
theorem opposite_cells {K x y : ℝ} (hx : 2*x ≤ K) (hy : 2*y ≤ K) :
    K^2/2 ≤ (K-x)*(K-y)+x*y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem cell {K x : ℝ} (hx : 0 ≤ x) (hu : x ≤ K) :
    K*min x (K-x)/2 ≤ x*(K-x) := by
  rcases le_total x (K-x) with h|h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

/-- Across a separated pair of rounded cells only edges incident to
exceptions can disappear. -/
theorem cell_pair {K x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    K^2-K*(x+y) ≤ (K-x)*(K-y)+x*y := by nlinarith

/-- Net loss for h wrong ordinary hubs and e wrong seed vertices.
The seed cut loses at most two edges for each wrong ordinary hub. -/
theorem rounding {g ref h e cost cross err : ℝ}
    (hh : 0 ≤ h) (he : 0 ≤ e)
    (hc : 10000*h ≤ cost)
    (hx : 2*e-2*h ≤ cross)
    (hp : err ≤ 8200*h+e/10)
    (hg : g ≤ ref - cost - cross + err) :
    g ≤ ref - 1700*h - 3*e/2 := by linarith

theorem parent_margin :
    (2250:ℝ)+1 < 20000 - 450000*(3/500) ∧
      (2250:ℝ)+4*120+450000*(6/500) ≤ 8200 ∧
      (22:ℕ)*20000+2250+4*120 ≤ 450000 := by norm_num

end
end Leiden.Modularity
