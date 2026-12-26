module

public import Leiden.Scale

@[expose] public section
/-! Passing from a fixed, labelled graph to the experiment with uniformly
assigned labels. The symmetry witness is an outcome bijection preserving
the mass of each outcome and intertwining the two exposure tests. -/

namespace Leiden
noncomputable section
open Finset
variable {V Ω : Type*} [DecidableEq V] {Ω₀ : Finset Ω}
    {p : Ω → ℝ} {C S : Finset V} {trace : Ω → Finset (Finset V)}
    {r : ℝ} {k h : ℕ}

def observed (W : Finset Ω) (mass : Ω → ℝ) (C : Finset V) (r : ℝ)
    (k h : ℕ) (F : Ω → Finset (Finset V)) (S : Finset V) : ℝ :=
  ∑ w ∈ W, if S ∈ hits C r k h (F w) then mass w else 0

def Relabel (W : Finset Ω) (mass : Ω → ℝ) (C : Finset V) (r : ℝ)
    (k h : ℕ) (F : Ω → Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ A ∈ C.powersetCard k, ∃ e : Ω ≃ Ω, (∀ w, w ∈ W ↔ e w ∈ W) ∧
    (∀ w ∈ W, mass w = mass (e w)) ∧
    ∀ w ∈ W, S ∈ hits C r k h (F w) ↔ A ∈ hits C r k h (F (e w))

theorem double_count (hc : #C = 2*k) (hs : Relabel Ω₀ p C r k h trace S) :
    observed Ω₀ p C r k h trace S = hazard Ω₀ p C r k h trace := by
  have hsym (A : Finset V) (ha : A ∈ C.powersetCard k) :
      observed Ω₀ p C r k h trace S = observed Ω₀ p C r k h trace A := by
    obtain ⟨e,he,hp,ht⟩ := hs A ha
    apply sum_equiv e he
    intro w hw
    simp only [hp w hw,ht w hw]
  have pos : (0:ℝ) < #(C.powersetCard k) := by
    rw [card_powersetCard,hc]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  apply mul_right_cancel₀ pos.ne'
  calc
    _ = ∑ _A ∈ C.powersetCard k, observed Ω₀ p C r k h trace S := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    _ = ∑ A ∈ C.powersetCard k, observed Ω₀ p C r k h trace A :=
      sum_congr rfl hsym
    _ = _ := by
      unfold observed hazard
      rw [sum_comm,sum_mul]
      apply sum_congr rfl
      intro w _
      classical
      have hi : hits C r k h (trace w) ⊆ C.powersetCard k := filter_subset _ _
      rw [sum_ite_mem,inter_eq_right.mpr hi,sum_const,nsmul_eq_mul,
          mul_assoc,div_mul_cancel₀ _ pos.ne',mul_comm]

/-- A fixed planted set, with a relabelling symmetry of the suppressed law. -/
theorem fixed_graph_bound {j : ℕ} (hr : 1 ≤ r) (hk : 20 ≤ k) (hc : #C = 2*k)
    (hp : ∀ w ∈ Ω₀, 0 ≤ p w) (ht : ∑ w ∈ Ω₀, p w = 1)
    (hn : ∀ w ∈ Ω₀, Nested C (trace w)) (hs : Relabel Ω₀ p C r k 1 trace S)
    (hj : 4*j ≤ (2*k).choose k) :
    0 < gain r k 1 k 0 ∧
    observed Ω₀ p C r k 1 trace S ≤ 2 / ((2*k).choose k : ℝ) ∧
    (1/98304:ℝ) ≤ stall k 1 j (observed Ω₀ p C r k 1 trace S) := by
  rw [double_count hc hs]
  exact theoremE hr hk hc hp ht hn hj

/-- An actual survival law can have additional ways of reaching the
trap. A one-sided recurrence is enough, even for varying hazards. -/
theorem survival {e a : ℝ} (P : ℕ → ℝ) (he : e ≤ 1)
    (start : a ≤ P 0) (step : ∀ t, P t * (1-e) ≤ P (t+1)) (j : ℕ) :
    a*(1-e)^j ≤ P j := by
  induction j with
  | zero => simpa using start
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr he)).trans (step j)

end
end Leiden
