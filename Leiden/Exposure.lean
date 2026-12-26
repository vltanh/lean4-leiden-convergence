module

public import Leiden.Barrier

@[expose] public section

/-! A finite conditional-probability argument. Guesses are fixed before
the experiment. Success at a marked visit includes the check of the
current denominator, so the bound never conditions on future success. -/
namespace Leiden.Split
noncomputable section
open Finset Real

theorem high_price {A K β : ℝ} (ha : 2 ≤ A) (ht : 0 ≤ β) :
    (K+β)/(4*A) ≤ max (K/(2*A)) (β/2) := by
  have hp : 0 < A := by linarith
  have hh := le_max_left (K/(2*A)) (β/2)
  have hl := le_max_right (K/(2*A)) (β/2)
  rw [div_le_iff₀ (by positivity : 0 < 2*A)] at hh
  rw [div_le_iff₀ (by positivity : 0 < 4*A)]
  have hβ : β/2 ≤ A*max (K/(2*A)) (β/2) := by
    nlinarith [mul_nonneg (show 0 ≤ A-1 by linarith)
      (show 0 ≤ max (K/(2*A)) (β/2) by linarith)]
  linarith

theorem low_price {A K β t : ℝ} (ha : 2 ≤ A) (hk : 0 < K)
    (ht : 2*exp (3*K/4) ≤ t) (hb : β/2 < K/(2*A)) :
    2*exp (A*(K/(2*A)))/t ≤ exp (-((K+β)/(4*A))) := by
  have hp : 0 < A := by linarith
  have hp' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h₁ : K/(2*A) ≤ K/2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2*A)]
    nlinarith
  have h₂ : (K+β)/(4*A) ≤ K/4 := by
    rw [div_le_iff₀ (by positivity : 0 < 4*A)]
    nlinarith
  have he : A*(K/(2*A)) = K/2 := by field_simp
  rw [he, div_le_iff₀ hp']
  calc
    _ = exp (-(K/4)) * (2 * exp (3*K/4)) := by
      rw [mul_left_comm,← exp_add,show -(K/4)+3*K/4=K/2 by ring]
    _ ≤ _ := mul_le_mul (exp_le_exp.mpr (by linarith)) ht (by positivity) (by positivity)

/-- At any light witness there are many S vertices which are not roots.
The number removed from the useful mass is at most the number of roots. -/
theorem many_movers {F : Finset ℕ} {a b : ℕ → ℝ} {r β L s : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ β) (ha : ∀ i ∈ F, 1 ≤ a i)
    (hb : ∀ i ∈ F, 0 ≤ b i)
    (hs : ∑ i ∈ F, a i = s) (hm : 32*r*(∑ i ∈ F, b i) ≤ s)
    (hk : exp L ≤ s/4) (hz : attraction F a b r β < exp L) :
    s/2 ≤ (∑ i ∈ useful F a b r, a i) - (#(useful F a b r):ℝ) := by
  have hret := retained_mass hr hb (a:=a)
  have hsmall := few_roots ht ha hz
  linarith [exp_pos L]

variable {Ω I : Type*}
def mass (p : Ω → ℝ) (F : Finset Ω) : ℝ := ∑ w ∈ F, p w

/-- After i marked visits, the mass of the remaining histories is at
most exp(-i*c). This only uses one-step conditional upper bounds. -/
theorem marked_visits (p : Ω → ℝ) (B : ℕ → Finset Ω) (c : ℝ) (m : ℕ)
    (h₀ : mass p (B 0) ≤ 1)
    (hs : ∀ i < m, mass p (B (i+1)) ≤ exp (-c)*mass p (B i)) :
    mass p (B m) ≤ exp (-(m:ℝ)*c) := by
  induction m with
  | zero => simpa using h₀
  | succ m ih =>
    have h := ih (fun i hi => hs i (by omega))
    apply (hs m (by omega)).trans
    apply (mul_le_mul_of_nonneg_left h (exp_pos (-c)).le).trans
    rw [← exp_add,Nat.cast_succ]
    apply exp_le_exp.mpr
    linarith

/-- For each certificate, mass factors can be checked separately at
every feasible past, represented by an arbitrary finite history key. -/
theorem fiber_step {J : Type*} [DecidableEq J] (p : Ω → ℝ) (B B' : Finset Ω)
    (past : Ω → J) (keys : Finset J) (c : ℝ)
    (h : ∀ w ∈ B, past w ∈ keys) (h' : ∀ w ∈ B', past w ∈ keys)
    (step : ∀ e ∈ keys, mass p (B'.filter fun w => past w = e) ≤
        exp (-c)*mass p (B.filter fun w => past w = e)) :
    mass p B' ≤ exp (-c)*mass p B := by
  unfold mass at *
  rw [← sum_fiberwise_of_maps_to h' p, ← sum_fiberwise_of_maps_to h p,mul_sum]
  exact sum_le_sum step

theorem union_bound (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (E : Finset Ω) (keys : Finset I) (B : I → Finset Ω)
    (hcov : ∀ w ∈ E, ∃ i ∈ keys, w ∈ B i) :
    mass p E ≤ ∑ i ∈ keys, mass p (B i) := by
  classical
  unfold mass
  calc
    _ ≤ ∑ w ∈ E, ∑ i ∈ keys, if w ∈ B i then p w else 0 := by
      apply sum_le_sum
      intro w hw
      obtain ⟨i,hi,hb⟩ := hcov w hw
      have hl := single_le_sum (f:=fun j => if w ∈ B j then p w else 0)
        (fun j _ => by by_cases hx : w ∈ B j <;> simp [hx,hp]) hi
      simpa [hb] using hl
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [sum_ite_mem]
      exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun w _ _ => hp w)

/-- The all-temperature obstruction. R (candidate target roots) and
M (marked visitors) are subsets of the original parent vertices.
R is empty in the high-attraction case. -/
theorem escape_certificate {V : Type*} (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (E : Finset Ω) (C : Finset V) (m : ℕ) (c : ℝ)
    (B : Finset V × Finset V → ℕ → Finset Ω)
    (hcov : ∀ w ∈ E, ∃ i ∈ C.powerset ×ˢ C.powerset, w ∈ B i m)
    (h₀ : ∀ i ∈ C.powerset ×ˢ C.powerset, mass p (B i 0) ≤ 1)
    (hs : ∀ i ∈ C.powerset ×ˢ C.powerset, ∀ j < m,
      mass p (B i (j+1)) ≤ exp (-c)*mass p (B i j)) :
    mass p E ≤ (4:ℝ)^#C * exp (-(m:ℝ)*c) := by
  apply (union_bound p hp E _ (fun i => B i m) hcov).trans
  apply (sum_le_card_nsmul _ _ _ (fun i hi => marked_visits p (B i) c m
    (h₀ i hi) (hs i hi))).trans
  rw [nsmul_eq_mul,card_product,card_powerset,← mul_pow,Nat.cast_pow]
  norm_num

theorem exponential_cost {n m : ℕ} {c a : ℝ}
    (h : 2*(n:ℝ)*log 4 ≤ m*c)
    (hu : a ≤ (4:ℝ)^n * exp (-(m:ℝ)*c)) :
    a ≤ exp (-(m:ℝ)*c/2) := by
  apply hu.trans
  rw [show (4:ℝ)^n = exp ((n:ℝ)*log 4) by rw [exp_natCast_mul, exp_log (by norm_num)],
      ← exp_add,exp_le_exp]
  linarith

end
end Leiden.Split
