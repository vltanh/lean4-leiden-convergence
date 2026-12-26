module

public import Leiden.Entry
public import Leiden.Robust

@[expose] public section

namespace Leiden
noncomputable section
open Finset

/-- The probability contribution of the entry event followed by j
unsuccessful independent shadow hierarchies, counting the first iteration. -/
def stall (k h j : ℕ) (e : ℝ) : ℝ := entryEvent k h * (1-e)^j

theorem stall_lower {k h j : ℕ} {e : ℝ} (hk : 20 ≤ k) (hh : 1 ≤ h) (hb : 4*h ≤ k)
    (he : e ≤ 1) (hj : (j:ℝ)*e ≤ 1/2) :
    (1/98304:ℝ) ≤ stall k h j e := by
  have hf := one_add_mul_le_pow (a:=-e) (by linarith) j
  rw [← sub_eq_add_neg] at hf
  have hz : (1/2:ℝ) ≤ (1-e)^j := by linarith
  have hh' := entry_bound hk hh hb
  apply le_trans _ (mul_le_mul hh' hz (by norm_num) (by linarith))
  norm_num

variable {V Ω : Type*} [DecidableEq V] {Ω₀ : Finset Ω} {p : Ω → ℝ}
    {C : Finset V} {trace : Ω → Finset (Finset V)} {r : ℝ} {k h j : ℕ}

/-- The reduced experiment has probability at least 1/98304 of remaining
at the strictly improvable partition through j iterations from singletons.
Only nestedness is required of the unlabelled histories. -/
theorem theoremE
    (hr : 1 ≤ r) (hk : 20 ≤ k) (hc : #C = 2*k)
    (hp : ∀ w ∈ Ω₀, 0 ≤ p w) (ht : ∑ w ∈ Ω₀, p w = 1)
    (hn : ∀ w ∈ Ω₀, Nested C (trace w))
    (hj : 4*j ≤ (2*k).choose k) :
    0 < gain r k 1 k 0 ∧
    hazard Ω₀ p C r k 1 trace ≤ 2 / ((2*k).choose k : ℝ) ∧
    (1/98304:ℝ) ≤ stall k 1 j (hazard Ω₀ p C r k 1 trace) := by
  have he := escape_bound hr (by omega) hc hp ht hn
  have hB : (2:ℝ) ≤ (2*k).choose k := by
    have h₁ := Nat.choose_le_middle 1 (2*k)
    rw [Nat.choose_one_right, show 2*k/2 = k by omega] at h₁
    exact_mod_cast (show 2 ≤ (2*k).choose k by omega)
  have hpos : (0:ℝ) < (2*k).choose k := by linarith
  refine ⟨?_,he,stall_lower hk (by omega) (by omega) ?_ ?_⟩
  · rw [planted_gain,mul_one]
    exact_mod_cast (show 0 < k by omega)
  · exact he.trans ((div_le_iff₀ hpos).mpr (by linarith))
  · apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg j)).trans
    rw [← mul_div_assoc,div_le_iff₀ hpos]
    have hj' : 4*(j:ℝ) ≤ (2*k).choose k := by exact_mod_cast hj
    linarith

theorem quadratic_gap
    (hr : 1 ≤ r) (hk : 20 ≤ k) (hh : 1 ≤ h) (hb : 4*h ≤ k) (hc : #C = 2*k)
    (hp : ∀ w ∈ Ω₀, 0 ≤ p w) (ht : ∑ w ∈ Ω₀, p w = 1)
    (hn : ∀ w ∈ Ω₀, Nested C (trace w)) (hj : 1 ≤ j)
    (htime : 2*j*(4*h * volume (2*k) (2*h)) ≤ (2*k).choose k) :
    gain r k h k 0 = (k:ℝ)*h ∧
    (1/98304:ℝ) ≤ stall k h j (hazard Ω₀ p C r k h trace) := by
  have he := robust_escape hr (by omega) hb hc hp ht hn
  have hpos : (0:ℝ) < (2*k).choose k := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 2*k)
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hh' : (j:ℝ)*hazard Ω₀ p C r k h trace ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg j)).trans
    rw [← mul_div_assoc,div_le_iff₀ hpos]
    have hm : 2*(j:ℝ)*((4*h * volume (2*k) (2*h):ℕ):ℝ) ≤ (2*k).choose k :=
      by exact_mod_cast htime
    linarith
  refine ⟨planted_gain _ _ _,stall_lower hk hh hb ?_ hh'⟩
  by_contra! hd
  nlinarith

/-- A witness for a non-optimal subset has a positive internal cut
if the two pieces are individually non-improving. -/
theorem minimal_cut {g g₁ g₂ w : ℝ} (hg : 0 < g)
    (h₁ : g₁ ≤ 0) (h₂ : g₂ ≤ 0) (he : g₁+g₂ = g-2*w) : 0 < w := by
  linarith

/-- A nonnegative desired gain against at most n alternatives, each
within β in log weight. Applicable after the outsiders have stayed put. -/
theorem softmax_step {ι : Type*} (F : Finset ι) (z : ι → ℝ) (i : ι) (hi : i ∈ F)
    {n : ℕ} (hn : #F ≤ n) {β : ℝ} (hz : ∀ j ∈ F, z j ≤ z i + β) :
    1 / ((n:ℝ)*Real.exp β) ≤ Real.exp (z i) / ∑ j ∈ F, Real.exp (z j) := by
  have hsum : 0 < ∑ j ∈ F, Real.exp (z j) := sum_pos
    (fun j _ => Real.exp_pos _) ⟨i,hi⟩
  have hn' : 0 < n := lt_of_lt_of_le (card_pos.mpr ⟨i,hi⟩) hn
  rw [div_le_div_iff₀ (by positivity) hsum, one_mul]
  calc
    _ ≤ ∑ _j ∈ F, Real.exp (z i + β) :=
      sum_le_sum (fun j hj => Real.exp_le_exp.mpr (hz j hj))
    _ = (#F:ℝ)*Real.exp (z i + β) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (n:ℝ)*Real.exp (z i + β) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add]; ring

theorem witness_probability {n : ℕ} (hn : 0 < n) {β : ℝ}
    (z : ℕ → ℝ) (hz : ∀ i < n, 1/((n:ℝ)*Real.exp β) ≤ z i) :
    Real.exp (-(n:ℝ)*β)/((n.factorial:ℝ)*(n:ℝ)^n) ≤
    (1/(n.factorial:ℝ)) * ∏ i ∈ range n, z i := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (prod_le_prod₀
    (s:=range n) (f:=fun _ => 1/((n:ℝ)*Real.exp β)) (g:=z) (fun _ _ => by positivity)
    (fun i hi => hz i (mem_range.mp hi))) (by positivity : (0:ℝ) ≤ 1/(n.factorial:ℝ)))
  rw [prod_const,card_range,neg_mul,Real.exp_neg,Real.exp_natCast_mul,div_pow,one_pow,mul_pow]
  apply le_of_eq
  ring

end
end Leiden
