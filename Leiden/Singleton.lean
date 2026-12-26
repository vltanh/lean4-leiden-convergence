module

public import Leiden.BallTrace

@[expose] public section

/-! A finite-time lower bound using raw rank/quarter vectors. Its
horizon is common to all adaptive continuations. No integrability
or assumption about the mean is needed. -/
namespace Leiden.Singleton
open Real Finset Leiden.CubicCuts Leiden.Mask Leiden.RefineTrace
  Leiden.CubicProcess Leiden.HeapGrowth Leiden.Tickets
noncomputable section
abbrev Draw (G : Ring) := Seed (centers G)

inductive Continuation (G : Ring) : ℕ → Type where
  | done : Continuation G 0
  | visit {t} (action : ∀ f : Draw G, Option (Leiden.BallTrace.First G f))
      (later : Draw G → Continuation G t) : Continuation G (t+1)

variable {G : Ring}

def credit : {t : ℕ} → Continuation G t → ℝ
  | _, .done => 1
  | _, .visit action later =>
      (∑ f : Draw G, if (action f).isSome then 0 else credit (later f)) /
        Fintype.card (Draw G)

theorem repeated (g : Geometry G) (sc : Scale G)
    {t : ℕ} (c : Continuation G t) :
    (1-exp (-(3*G.n/10^24)))^t ≤ credit c := by
  let p := exp (-(3*G.n/10^24))
  have hp : p ≤ 1 := exp_le_one_iff.mpr (by linarith [G.np])
  have lo := sub_nonneg.mpr hp
  induction c with
  | done => simp [credit]
  | @visit t action later ih =>
    let z := fun S => (1-failed G S)*(1-p)^t
    have hm : 1-p ≤ ∑ S ∈ (centers G).powerset, mass (centers G) S * (1-failed G S) := by
      simp_rw [mul_sub,mul_one]
      rw [sum_sub_distrib,total]
      exact sub_le_sub_left ((cap g).trans (rate sc)) _
    have step (f : Draw G) :
        z (marks f) ≤ if (action f).isSome then 0 else credit (later f) := by
      cases h : action f with
      | some x => simp [z,failed,cover g (Leiden.BallTrace.convertFirst x)]
      | none =>
        simp only [Option.isSome_none,Bool.false_eq_true, ite_false]
        apply le_trans _ (ih f)
        apply mul_le_of_le_one_left (pow_nonneg lo t)
        unfold failed
        split <;> norm_num
    simp only [credit]
    apply le_trans _ (div_le_div_of_nonneg_right (sum_le_sum (fun f _ => step f))
      (Nat.cast_nonneg (Fintype.card (Draw G))))
    rw [average (centers G) z,pow_succ']
    apply (mul_le_mul_of_nonneg_right hm (pow_nonneg lo t)).trans
    rw [sum_mul]
    apply sum_le_sum
    intro S _
    exact le_of_eq (mul_assoc _ _ _)

def retained (a : Entry) (β : ℝ) {U : Units G} {t : ℕ}
    (f : Early G U ⊕ Continuation G t) := weight a β * Sum.elim (fun _ => 0) credit f

theorem cubic_singleton (g : Geometry G) (sc : Scale G) {a : Entry} (sz : Size a G.n)
    {β : ℝ} (cold : 64 ≤ β) (U : Units G) :
    (∃ i ∈ G.cores, ∃ X ⊆ G.core i, 0 < Leiden.General.delta G.w (G.core i) ∅ X) ∧
    (∀ i ∈ G.cores, ∀ x ∈ G.core i, ∀ Y, G.dst i Y →
      Leiden.General.delta G.w (G.core i) Y {x} ≤ 0) ∧
    ∃ T : ℕ, ∀ f : ∀ t, Early G U ⊕ Continuation G t,
      exp (G.n/10^24) < ∑ t ∈ range T, retained a β (f t) := by
  refine ⟨missed g,fun _ hi _ hx _ hy => singleton g sc.big hi hx hy,?_⟩
  let p := exp (-(3*G.n/10^24))
  let v := exp (-G.n/10^26)
  have hp : p ≤ 1 := exp_le_one_iff.mpr (by linarith [G.np])
  have hq : 1-p < 1 := sub_lt_self _ (exp_pos _)
  have e : exp (G.n/10^24) < v*(1-(1-p))⁻¹ := by
    rw [sub_sub_cancel, ← div_eq_mul_inv]
    unfold v p
    rw [← exp_sub, exp_lt_exp]
    linarith [G.np]
  have h := ((hasSum_geometric_of_lt_one (sub_nonneg.mpr hp) hq).mul_left v).tendsto_sum_nat
  obtain ⟨T,hT⟩ := (h.eventually_const_lt e).exists
  refine ⟨T,fun f => lt_of_lt_of_le hT ?_⟩
  apply sum_le_sum
  intro t _
  cases f t with
  | inl x => exact (not_lt.mpr (no_change g U x.hi x.layers x.label x.hy) x.gain).elim
  | inr y =>
    exact mul_le_mul (entry sz cold G.np) (repeated g sc y)
      (pow_nonneg (sub_nonneg.mpr hp) t) ((exp_pos _).le.trans (entry sz cold G.np))
end
end Leiden.Singleton
