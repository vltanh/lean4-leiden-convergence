module

public import Leiden.Budget

@[expose] public section

namespace Leiden.Modularity.Budget
open Finset Real
noncomputable section

/-- In the low-attraction case representatives are local to the cell.
At an earlier time qualifying targets are indexed by a subset of the
later useful blocks, with no two targets sharing a later block. -/
theorem representative_weight {I J : Type*} {R : Finset I} {U : Finset J}
    (f : I → J) (a b loss : J → ℝ) (v : I → ℝ) (β K : ℝ)
    (ht : 0 ≤ β) (hm : Set.MapsTo f (↑R) (↑U)) (hi : Set.InjOn f (↑R))
    (hb : ∀ i ∈ R, b (f i) ≤ a (f i))
    (hl : ∀ i ∈ R, loss (f i) ≤ 15*a (f i)/16)
    (hv : ∀ i ∈ R, v i ≤ a (f i)+b (f i))
    (hz : ∑ j ∈ U, exp (β*(a j-loss j)) ≤ exp (K/128)) :
    ∑ i ∈ R, exp (β*v i) ≤ exp (K/4) := by
  classical
  let z := fun j => exp (β*(a j-loss j))
  have hu : ∑ i ∈ R, z (f i) ≤ exp (K/128) := by
    rw [← sum_image hi]
    exact (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm)
      (fun _ _ _ => (exp_pos _).le)).trans hz
  calc
    _ ≤ ∑ i ∈ R, exp (31*K/128)*z (f i) := by
      apply sum_le_sum
      intro i hir
      have hh := (single_le_sum (f:=fun j => z (f j))
        (fun _ _ => (exp_pos _).le) hir).trans hu
      have hx := exp_le_exp.mp hh
      apply (local_price (hb i hir) (hl i hir) (hv i hir) ht).trans
      unfold z
      rw [← exp_natCast_mul,← exp_add,exp_le_exp]
      push_cast
      linarith
    _ ≤ exp (31*K/128)*exp (K/128) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hu (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- Only one distinguished first local arrival and one passive
partner per useful block are lost when marking historical arrivals. -/
theorem marked_count {k usefulMass roots connectors marked : ℝ}
    (hk : 0 ≤ k) (hu : 7*k/50 ≤ usefulMass) (hr : roots ≤ k/500)
    (hc : connectors ≤ k/8)
    (ha : usefulMass ≤ connectors + 2*roots + marked) : k/100 ≤ marked := by
  linarith

theorem light_price {K β t D z : ℝ} (hk : 0 ≤ K) (ht : 0 ≤ β)
    (ht' : β/16 < K/128) (hl : 2*exp (3*K/4) ≤ t)
    (hd : t/2 ≤ D) (hz : z ≤ exp (K/4)) :
    z/D ≤ exp (-((K+β)/256)) := by
  have hp : 0 < t := by linarith [exp_pos (3*K/4)]
  apply (Leiden.Split.hit_bound hp hd hz).trans
  rw [div_le_iff₀ hp]
  calc
    _ = exp (-(K/2))*(2*exp (3*K/4)) := by
      rw [mul_left_comm,← exp_add,show -(K/2)+3*K/4=K/4 by ring]
    _ ≤ _ := mul_le_mul (exp_le_exp.mpr (neg_le_neg ((two_prices hk ht).2 ht')))
      hl (by positivity) (by positivity)

theorem enough_cells {total bad stay capacity : ℝ}
    (hc : 0 < capacity) (ht : 0 ≤ total)
    (hl : 99*(capacity*total) ≤ 100*stay)
    (hb : stay ≤ capacity*(total-bad) + capacity*bad/2) :
    2*bad ≤ total := by
  apply le_of_mul_le_mul_left _ hc
  nlinarith

end
end Leiden.Modularity.Budget
