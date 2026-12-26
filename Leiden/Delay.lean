module

public import Leiden.Waiting

@[expose] public section

namespace Leiden.Modularity
open Real
noncomputable section

/-- Record the conditional escaping mass within each stay count. The
last hypothesis concerns feasible moves, not the probability of staying.
A positive conditional mass requires a witness at that count. -/
def CanEscape (S B J d M t stayed : ℝ) : Prop :=
  ∃ x h e g : ℝ, 0 ≤ x ∧ 0 ≤ h ∧ 0 ≤ e ∧ 0 < g ∧
    g ≤ take S B J d t M x - 1700*h - 3*e/2 ∧
    t ≤ stayed + x + 4*120*h

theorem escape_rate {S B J d M θ : ℝ} {k : ℕ}
    (hm : 0 < M) (ht : 0 ≤ θ)
    (hb : base S B J d (10*k) M ≤ (10*k)/50)
    (hf : 45/10 ≤ d*(S+B-d*(10*k))/M)
    (t : Trials (cap (exp (θ/8))) (10*k)) (esc : ℕ → ℝ)
    (he : ∀ i, esc i ≤ 1)
    (hw : ∀ i, 0 < esc i → CanEscape S B J d M (10*k) i) :
    t.avg esc ≤ exp (-(k:ℝ)*(3/2+θ)) := by
  apply le_trans (t.mono ?_) (bounded_tail ht t)
  intro i
  split
  · exact he i
  · next hi =>
    by_contra! h
    obtain ⟨x,a,b,g,hx,ha,hb',hg,hr,hc⟩ := hw i h
    have h' := necessary hm hx ha hb' hb hf hr hg hc
    have h'' : 9*(k:ℝ) ≤ i := by linarith
    exact hi (by exact_mod_cast h'')

/-- Lower bound on the expectation by the geometric tail, including
the price of the initial queue. A tail is indexed starting at zero. -/
theorem mean_of_entry {tail : ℕ → ℝ} {mean p a : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1)
    (hme : HasSum tail mean)
    (h : ∀ j, a*(1-p)^j ≤ tail j) :
    a/p ≤ mean := by
  have hq : 0 ≤ 1-p := by linarith
  have hq' : 1-p < 1 := by linarith
  have hl := hasSum_le h ((hasSum_geometric_of_lt_one hq hq').mul_left a) hme
  rwa [sub_sub_cancel, ← div_eq_mul_inv] at hl

/-- Exact finite lower bound with 120r tips and an exp(-15r)
entry event. The true escape law can vary between attempts. -/
theorem bounded_mean {r : ℕ} {θ mean : ℝ} {tail : ℕ → ℝ}
    (ht : 0 ≤ θ) (hme : HasSum tail mean)
    (hs : ∀ j, exp (-15*r)*(1-exp (-(↑(12*r) : ℝ)*(3/2+θ)))^j ≤ tail j) :
    exp ((r:ℝ)*(3 + 12*θ)) ≤ mean := by
  have hu : exp (-(↑(12*r) : ℝ)*(3/2+θ)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
  apply le_trans _ (mean_of_entry (exp_pos _) hu hme hs)
  rw [← exp_sub]
  apply exp_le_exp.mpr
  push_cast
  exact le_of_eq (by ring)

/-- A conditional per-attempt hazard bound implies the required
survival domination without an independence assumption. -/
theorem survival {p a : ℝ} (tail : ℕ → ℝ) (hp : p ≤ 1)
    (h0 : a ≤ tail 0)
    (hstep : ∀ i, tail i - tail (i+1) ≤ p * tail i) :
    ∀ j, a*(1-p)^j ≤ tail j := by
  intro j
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    linarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp),hstep j]

end
end Leiden.Modularity
