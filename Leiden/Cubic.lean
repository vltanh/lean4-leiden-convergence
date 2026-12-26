module

public import Leiden.Waiting

@[expose] public section
namespace Leiden.Cubic
open Real

theorem interval {s M n : ℝ} (h : (s^2-1)/4 < 2*M) (hm : M ≤ 2*n) :
    s^2 < 16*n+1 := by linarith

theorem port_cut {z e u c : ℝ} (h : z ≤ 100*u+e)
    (he : 2*e/100 ≤ c) (hu : u-e ≤ c) (hc : 0 ≤ c) : z ≤ 10000*c := by
  linarith

theorem subdivide {z z' c c' : ℝ} (hb : z ≤ 10000*c) (hc : c ≤ c')
    (h : z' ≤ 2*z+c') (hp : 0 ≤ c') : z'/30000 ≤ c' := by linarith

theorem mark_charge {y c t : ℝ} (hy : 0 ≤ y)
    (expansion : y/30000 ≤ c) (paths : 2*t - y/240000 ≤ c) :
    y/90000 ≤ c-t := by linarith

theorem aligned {z c penalty g : ℝ} (cut : 2 ≤ c) (expansion : z/30000 ≤ c)
    (hp : penalty ≤ z/60000) (hg : g ≤ 1-c+penalty) : g ≤ 0 := by linarith

theorem opposite {b h x y c d t u g : ℝ}
    (tuning : 90000*(h-b+1) < b/10000)
    (left : x/90000 ≤ c-t) (right : y/90000 ≤ d-u)
    (gain : g ≤ 1+h-(b-t-u+c+d)) (prog : 0 < g) :
    x+y < b/10000 := by linarith

/-- Disjoint matched pairs force distinct deviations even after aggregation. -/
theorem pair_injection {ι V : Type*} [DecidableEq V] (pairs : Finset ι)
    (wrong : Finset V) (f : ι → V) (hf : Set.InjOn f pairs)
    (hw : ∀ i ∈ pairs, f i ∈ wrong) : pairs.card ≤ wrong.card := by
  rw [← Finset.card_image_of_injOn hf]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr hw)

theorem rare {b : ℝ} (hb : 0 ≤ b) :
    exp (b/10000 * log 4) * exp (-(b/50)*(3/160)) ≤ exp (-(9*b/40000)) := by
  rw [← exp_add, exp_le_exp]
  have h : log 2 ≤ 3/4 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)]
    have h' : (35/32:ℝ) ≤ exp (3/32) := by linarith [add_one_le_exp (3/32)]
    have h'' := pow_le_pow_left₀ (by norm_num) h' 8
    rw [← exp_natCast_mul] at h''
    norm_num at h''
    linarith
  have h4 : log 4 ≤ 3/2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith
  nlinarith
end Leiden.Cubic
