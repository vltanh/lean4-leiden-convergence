module

public import Leiden.Switch

@[expose] public section

/-! Complement cuts with density threshold α. The auxiliary component has
order 2N and degree at most α(N+n). A full shore attains the bound. -/
namespace Leiden.Padding
open Finset
noncomputable section

theorem minimum {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {α : ℝ} (ha : 0 ≤ α) (N : ℕ) (size : Fintype.card W = 2*N)
    (edges : W → W → ℝ) (nonneg : ∀ x y, 0 ≤ edges x y)
    (degree : ∀ x, ∑ y, edges x y ≤ α * (N + (Fintype.card V : ℝ)))
    (L : Finset W) (half : L.card = N)
    (full : ∀ x ∈ L, ∑ y ∈ Lᶜ, edges x y = α * (N + (Fintype.card V : ℝ)))
    (cut : Finset V → ℝ) (z : ℝ) :
    (∀ X : Finset V, z ≤ α * X.card * ((Fintype.card V : ℝ) - X.card) - cut X) ↔
    (∀ (X : Finset V) (Y : Finset W), Y.card ≤ N →
      z ≤ α * (X.card + (Y.card : ℝ)) *
        ((Fintype.card V : ℝ) + Fintype.card W - X.card - Y.card) -
        (cut X + ∑ x ∈ Y, ∑ y ∈ Yᶜ, edges x y)) := by
  constructor
  · intro h X Y hy
    have bound : ∑ x ∈ Y, ∑ y ∈ Yᶜ, edges x y ≤
        (Y.card : ℝ) * (α * (N + (Fintype.card V : ℝ))) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x _ =>
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => nonneg x y)).trans
          (degree x)
    rw [size]
    push_cast
    have slack := mul_nonneg (mul_nonneg ha
      (sub_nonneg.mpr (Nat.cast_le.mpr hy : (Y.card : ℝ) ≤ N)))
      (by positivity : (0 : ℝ) ≤ Y.card + 2*(X.card : ℝ))
    linarith only [h X, bound, slack]
  · intro h X
    have e := h X L half.le
    rw [sum_congr rfl full, sum_const, nsmul_eq_mul, half, size] at e
    push_cast at e
    linarith only [e]

end
end Leiden.Padding
