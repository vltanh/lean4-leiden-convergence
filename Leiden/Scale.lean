module

public import Leiden.Time

@[expose] public section

namespace Leiden
open Finset

theorem central_lower (k : ℕ) : 2^k ≤ (2*k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,Nat.choose_succ_succ',pow_succ]
    have h₁ := Nat.choose_le_succ (2*k) k
    rw [Nat.succ_eq_add_one] at h₁
    have h₂ := Nat.choose_symm_half k
    omega

/-- A horizon exponential in the graph order (n=3k+1). -/
theorem exponential_horizon {V Ω : Type*} [DecidableEq V]
    {Ω₀ : Finset Ω} {p : Ω → ℝ} {C : Finset V}
    {trace : Ω → Finset (Finset V)} {r : ℝ} {k : ℕ}
    (hr : 1 ≤ r) (hk : 20 ≤ k) (hc : #C = 2*k)
    (hp : ∀ w ∈ Ω₀, 0 ≤ p w) (ht : ∑ w ∈ Ω₀, p w = 1)
    (hn : ∀ w ∈ Ω₀, Nested C (trace w)) :
    (1/98304:ℝ) ≤ stall k 1 (2^(k-2)) (hazard Ω₀ p C r k 1 trace) := by
  have he : 4 * 2^(k-2) ≤ (2*k).choose k := by
    apply le_trans _ (central_lower k)
    rw [show 4 = (2:ℕ)^2 by rfl,← pow_add,show 2+(k-2)=k by omega]
  exact (theoremE hr hk hc hp ht hn he).2.2

/-- A first-level escape-compatible refinement cannot have too many
best choices. Good choices grow the maximum. Only pair creations can
cause a skipped visit and at most one such creation is good. -/
theorem nongreedy_count {k good bad skipped largest : ℕ}
    (total : 2*k = good+bad+skipped) (out : largest ≤ k)
    (grow : good+1 ≤ largest) (skip : skipped ≤ bad+1) : k ≤ 2*bad := by
  omega

/-- A strict change sequence in the rational, scaled quality potential. -/
theorem changes_bound (f : ℕ → ℤ) {steps p q m absent : ℕ}
    (inc : ∀ i < steps, f i < f (i+1))
    (lo : -(p:ℤ)*absent ≤ f 0) (hi : f steps ≤ ((q:ℤ)-p)*m) :
    (steps:ℤ) ≤ ((q:ℤ)-p)*m + (p:ℤ)*absent := by
  have hs (i : ℕ) (h : i ≤ steps) : f 0 + (i:ℤ) ≤ f i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ := ih (by omega)
      have h₂ := inc i h
      omega
  linarith [hs steps le_rfl]

/-- For h=t and k=4t the volume exponent is strictly subcentral.
The exponential base of the ratio is at most 256/729. -/
theorem robust_scale (t : ℕ) :
    volume (2*(4*t)) (2*t) * 729^t ≤ 4^(4*t) * 256^t := by
  have h := volume_bound (n:=2*(4*t)) (m:=2*t) (by omega)
  rw [show 2*(4*t)-2*t=6*t by omega,pow_mul,
    show 2*(4*t)=4*t+4*t by omega,pow_add] at h
  rw [show 256=(4:ℕ)^4 by rfl,← pow_mul,show 2*(4*t)=4*t+4*t by omega]
  exact h

end Leiden
