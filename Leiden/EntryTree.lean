module

public import Leiden.ShuffledWait

@[expose] public section

/-! Charge the entry event one elementary draw at a time. The
continuations after a first-visit and a second-visit merger can be
different. A heap priority prefix is read as independent fair bits. -/
namespace Leiden.EntryTree
open Finset Real Leiden.CubicCuts Leiden.General Leiden.PortGeometry
  Leiden.ActualScan Leiden.ShuffledWait Leiden.CubicProcess Leiden.CubicLaw
  Leiden.Layout
noncomputable section

variable {G : Ring} {N : ℝ} {m : ℕ} {pad : Padding G m} {U : Units G}

def stay (β x : ℝ) := 1/(1+exp (β*(1-x)))

/-- A finite execution tree up to first strict change, with any
nonnegative continuation on uncontrolled branches. Counters bound
the remaining number of matching pairs and priority bits. -/
inductive Run (pad : Padding G m) (U : Units G) (β : ℝ) (t : ℕ) : ℕ → ℕ → ℝ → Prop where
  | ready {a b v} (h : Stage pad t v) : Run pad U β t a b v
  | early {a b v} (e : Early G U) : Run pad U β t a b v
  | mix {a b} (noise : Noise) (v : ℕ → ℝ)
      (each : ∀ i ∈ noise.ids, Run pad U β t a b (v i)) :
      Run pad U β t a b (∑ i ∈ noise.ids, noise.w i * v i)
  | bit {a b u v} (ok : Run pad U β t a b u) (other : 0 ≤ v) :
      Run pad U β t a (b+1) ((u+v)/2)
  | pair {a b u v w} (j : ℕ) (level : j ≤ 110)
      (first : Run pad U β t a b u) (second : Run pad U β t a b v) (other : 0 ≤ w) :
      Run pad U β t (a+1) b
        ((1-stay β (pen G j))*u+stay β (pen G j)*
          ((1-stay β (pen G j))*v+stay β (pen G j)*w))

def price (a b : ℕ) := exp (-(a:ℝ)*(15/10^18)-(b:ℝ))

theorem pair_step {β x z u v w : ℝ} (hx : x ≤ 1/128) (hc : 20 ≤ β)
    (hz : 0 ≤ z) (hu : z ≤ u) (hv : z ≤ v) (hw : 0 ≤ w) :
    exp (-(15/10^18))*z ≤
      (1-stay β x)*u+stay β x*((1-stay β x)*v+stay β x*w) := by
  have hp : 0 ≤ stay β x := by unfold stay; positivity
  have hs : 0 ≤ 1-stay β x := by
    unfold stay
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith [exp_pos (β*(1-x))]
  apply (mul_le_mul_of_nonneg_right (Dyadic.pair_contraction (p := x) (β := β) (by nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hx)])) hz).trans
  change (1-stay β x^2)*z ≤ _
  rw [show (1-stay β x^2)*z =
    (1-stay β x)*z + stay β x*((1-stay β x)*z+stay β x*0) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left hu hs)
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hv hs)
      (mul_le_mul_of_nonneg_left hw hp)) hp)

theorem value (p : Ports G N) (large : 384*(2:ℝ)^220 ≤ G.n) {β : ℝ} (cold : 20 ≤ β)
    {a b t : ℕ} {v : ℝ} (h : Run pad U β t a b v) : price a b * budget G t ≤ v := by
  have hz : hazardBound G ≤ 1 := exp_le_one_iff.mpr (by linarith [G.np])
  have nn : 0 ≤ budget G t := sum_nonneg fun _ _ => pow_nonneg (sub_nonneg.mpr hz) _
  induction h with
  | @ready a b v h =>
    have cheap : price a b ≤ 1 := exp_le_one_iff.mpr (by
      linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b])
    exact (mul_le_of_le_one_left nn cheap).trans (wait p h)
  | early e => exact (e.gain.not_ge
      (no_change (geometry p) U e.hi e.layers e.label e.hy)).elim
  | mix noise v _ ih =>
    apply le_trans _ (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (ih i hi)
      (noise.pos i hi)))
    rw [← sum_mul,noise.normalized,one_mul]
  | @bit a b u v _ hv ih =>
    have h : exp (-1) ≤ 1/2 := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
    have e : price a (b+1) = exp (-1)*price a b := by
      unfold price; rw [← exp_add]; push_cast; ring_nf
    rw [e,mul_assoc]
    apply (mul_le_mul_of_nonneg_right h (mul_nonneg (exp_pos _).le nn)).trans
    unfold price at ih
    linarith
  | @pair a b u v w j level _ _ hw ih1 ih2 =>
    have hi : pen G j ≤ 1/128 := by
      unfold pen
      rw [div_le_iff₀ G.np,mul_assoc,← pow_add]
      have z : (2:ℝ)^(j+j) ≤ 2^220 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have e : price (a+1) b = exp (-(15/10^18))*price a b := by
      unfold price; rw [← exp_add]; push_cast; ring_nf
    rw [e,mul_assoc]
    exact pair_step hi cold (mul_nonneg (exp_pos _).le nn) ih1 ih2 hw

theorem shuffled_cubic (p : Ports G N) (large : 384*(2:ℝ)^220 ≤ G.n) :
    (∃ i ∈ G.cores, ∃ X ⊆ G.core i, 0 < delta G.w (G.core i) ∅ X) ∧
    ∃ t, ∀ {m} {pad : Padding G m} {U : Units G} {β : ℝ} {a b : ℕ} {v : ℝ},
      20 ≤ β → (a:ℝ) ≤ G.n → (b:ℝ) ≤ G.n/10^29 →
      Run pad U β t a b v → exp (13*G.n/10^17) < v := by
  obtain ⟨t,ht⟩ := horizon G
  refine ⟨missed (geometry p), t, ?_⟩
  intro m pad U β a b v cold ha hb run
  apply ht.trans_le
  apply le_trans _ (value p large cold run)
  have hz : hazardBound G ≤ 1 := exp_le_one_iff.mpr (by linarith [G.np])
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => pow_nonneg (sub_nonneg.mpr hz) _)
  unfold price
  rw [exp_le_exp]
  linarith [G.np]

end
end Leiden.EntryTree
