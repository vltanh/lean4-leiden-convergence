module

public import Leiden.Typical

@[expose] public section

/-! From the two finite visit trees to the probability of hitting
a high state in an arbitrary number of attempts. -/
namespace Leiden.Outer
open Real Leiden.Landscape Leiden.Typical
noncomputable section

theorem low_queue {ι : Type*} (S : Finset ι) (y : ℕ → ι → ℝ) (n : ℕ)
    (start : ∀ i ∈ S, y 0 i < 1/10^6)
    (nonneg : ∀ j ≤ n, ∀ i ∈ S, 0 ≤ y j i)
    (budget : ∀ j ≤ n, ∑ i ∈ S, loss (y j i) ≤ 3/10^9)
    (jump : ∀ j < n, ∀ i ∈ S, y (j+1) i ≤ y j i + 1/4) :
    ∀ i ∈ S, y n i < 1/10^6 := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have h := ih (fun j hj => nonneg j (by omega)) (fun j hj => budget j (by omega))
      (fun j hj => jump j (by omega))
    rcases dichotomy (y (n+1)) (nonneg _ le_rfl) (budget _ le_rfl) with lo|⟨i,hi,hhi⟩
    · exact lo
    · have h1 := jump n (by omega) i hi
      linarith [h i hi]

/-- The score of an explicit partition gives a global quality gap
even if the largest individual improving move is very small. -/
theorem benchmark {best ref current m E : ℝ}
    (hm : 0 < m) (he : m ≤ 3*E) (hlarge : 16*10^9 ≤ E)
    (low : current ≤ ref+2) (split : ref+E/(5*10^9) ≤ best) :
    1/(40*10^9) ≤ best/m-current/m := by
  rw [← sub_div, le_div_iff₀ hm]
  linarith

/-- Input cover: each new hit is exceptional or witnesses an
almost monochromatic union in at least one of the two cores. -/
theorem finite_horizon {n a N : ℕ} (price : 3*(a:ℝ) + N/100000 ≤ n/400)
    (left right : ℕ → Run n 0) (hit : ℕ → ℝ) (bad : ℝ) (init : hit 0 = 0)
    (cover : ∀ i, hit (i+1)-hit i ≤ bad + risk a (left i) + risk a (right i))
    (time : ℕ) :
    hit time ≤ time * (bad + 2*exp (-(N:ℝ)/100000)) := by
  induction time with
  | zero => simp [init]
  | succ i ih =>
    push_cast
    linarith only [ih, cover i, exponential (left i) price, exponential (right i) price]

theorem restarts {r steps err rate : ℝ} (h : err ≤ exp (-(3*rate)))
    (hr : 0 ≤ r) (hr' : r ≤ exp rate)
    (hs : 0 ≤ steps) (hs' : steps ≤ exp rate) :
    r * steps * err ≤ exp (-rate) := by
  apply (mul_le_mul_of_nonneg_left h (mul_nonneg hr hs)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hr' hs' hs (exp_pos _).le)
    (exp_pos (-(3*rate))).le).trans
  rw [← exp_add, ← exp_add]
  exact le_of_eq (by congr 1; ring)

end
end Leiden.Outer
