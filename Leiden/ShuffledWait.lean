module

public import Leiden.ActualScan

@[expose] public section

/-! Direct truncated waiting times. A failed branch can end the
experiment at the first strict move. The sampler draws one padded
permutation for all cores, then uses its restriction in the source. -/
namespace Leiden.ShuffledWait
open Finset Real Leiden.CubicCuts Leiden.Mask Leiden.General Leiden.PortGeometry
  Leiden.Shuffle Leiden.ActualScan Leiden.CubicProcess Leiden.RefineTrace
  Leiden.CubicLaw Leiden.HeapGrowth
noncomputable section

variable {G : Ring} {N : ℝ} {m : ℕ} {pad : Padding G m}

inductive Exit (pad : Padding G m) (r : Input G m) : Prop where
  | original {i a Y} (hi : i ∈ G.cores) (ha : a ∈ G.core i) (hy : G.dst i Y)
      (gain : 0 < delta G.w (G.core i) Y {a}) : Exit pad r
  | higherLevel {i Y} (hi : i ∈ G.cores) (rec : Record pad r i)
      (layers : List Labels) (label : ℕ) (hy : G.dst i Y)
      (gain : 0 < delta G.w (G.core i) Y
        ((G.core i).filter (fun a => higher rec.final layers a = label))) : Exit pad r

theorem obstruction_of_exit (p : Ports G N) {r : Input G m} (h : Exit pad r) :
    Escape G (Tickets.marks (draw r)) := by
  have big : 3 ≤ G.n := by rw [p.order]; unfold K; linarith [p.large]
  cases h with
  | original hi ha hy hg =>
    exact (hg.not_ge (singleton (geometry p) (scale p).big hi ha hy)).elim
  | higherLevel hi rec layers label hy gain =>
    exact cover (geometry p) (BallTrace.convertFirst
      ⟨_,hi,roundOf (geometry p) big hi rec,layers,label,_,hy,gain⟩)

def hazardBound (G : Ring) := exp (-(153*G.n/10^18))

theorem sharper (p : Ports G N) : hazard G ≤ hazardBound G := by
  have c : (G.cores.card:ℝ) ≤ exp (G.n/10^27) := by
    apply le_trans _ (add_one_le_exp _)
    rw [p.count,p.order]; unfold K; linarith [p.large]
  apply (cap (geometry p)).trans
  apply (mul_le_mul_of_nonneg_right c (exp_pos _).le).trans
  unfold hazardBound
  rw [← exp_add, exp_le_exp,p.order,p.marked]
  unfold links ideal K
  linarith [p.large]

def avg (f : Input G m → ℝ) := (∑ r, f r) / Fintype.card (Input G m)

theorem escape (p : Ports G N) (stop : Input G m → Bool)
    (legal : ∀ r, stop r = true → Exit pad r) :
    avg (fun r => if stop r then 1 else 0) ≤ hazardBound G := by
  have b (r : Input G m) :
      (if stop r then (1:ℝ) else 0) ≤ failed G (Tickets.marks (draw r)) := by
    split
    next h => simp [failed,obstruction_of_exit p (legal r h)]
    next => unfold failed; split <;> norm_num
  apply (div_le_div_of_nonneg_right (sum_le_sum (fun r _ => b r))
    (Nat.cast_nonneg (Fintype.card (Input G m)))).trans
  rw [uniform m (fun f : Tickets.Seed (centers G) => failed G (Tickets.marks f)),
    Tickets.average]
  exact sharper p

/-- Each adaptive stage can mix over arbitrary residual randomness.
The final 1 counts the current iteration with its missed split. -/
inductive Stage (pad : Padding G m) : ℕ → ℝ → Prop where
  | terminal : Stage pad 0 1
  | mix {t} (noise : Noise) (v : ℕ → ℝ) (each : ∀ i ∈ noise.ids, Stage pad t (v i)) :
      Stage pad t (∑ i ∈ noise.ids, noise.w i * v i)
  | visit {t} (stop : Input G m → Bool) (v : Input G m → ℝ)
      (legal : ∀ r, stop r = true → Exit pad r)
      (later : ∀ r, stop r = false → Stage pad t (v r)) :
      Stage pad (t+1) (1+avg (fun r => if stop r then 0 else v r))

def budget (G : Ring) (t : ℕ) := ∑ j ∈ range (t+1), (1-hazardBound G)^j

theorem wait (p : Ports G N) {t : ℕ} {v : ℝ} (h : Stage pad t v) : budget G t ≤ v := by
  have hz : hazardBound G ≤ 1 := exp_le_one_iff.mpr (by linarith [G.np])
  induction h with
  | terminal => simp [budget]
  | mix noise v _ ih =>
    apply le_trans _ (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (ih i hi)
      (noise.pos i hi)))
    rw [← sum_mul,noise.normalized,one_mul]
  | @visit t stop v legal _ ih =>
    have b : 0 ≤ budget G t :=
      sum_nonneg (fun _ _ => pow_nonneg (sub_nonneg.mpr hz) _)
    have e : budget G (t+1) = 1+(1-hazardBound G)*budget G t := by
      unfold budget
      rw [sum_range_succ',pow_zero,add_comm,mul_sum]
      simp_rw [pow_succ']
    rw [e]
    apply add_le_add le_rfl
    have z (r : Input G m) :
        (1-(if stop r then (1:ℝ) else 0))*budget G t ≤
        if stop r then 0 else v r := by
      cases h : stop r with
      | true => simp
      | false => simpa using ih r h
    apply (mul_le_mul_of_nonneg_right (sub_le_sub_left (escape p stop legal) 1) b).trans
    apply le_trans _ (div_le_div_of_nonneg_right (sum_le_sum fun r _ => z r)
      (Nat.cast_nonneg (Fintype.card (Input G m))))
    have hp : (0:ℝ) < Fintype.card (Input G m) := by exact_mod_cast Fintype.card_pos
    unfold avg
    rw [← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    apply le_of_eq
    field_simp

theorem horizon (G : Ring) :
    ∃ t, exp (13*G.n/10^17) < exp (-(2*G.n/10^17)) * budget G t := by
  have hz : hazardBound G ≤ 1 := exp_le_one_iff.mpr (by linarith [G.np])
  have h := hasSum_geometric_of_lt_one (sub_nonneg.mpr hz)
    (sub_lt_self (1:ℝ) (show 0 < hazardBound G from exp_pos _))
  have e : exp (13*G.n/10^17) < exp (-(2*G.n/10^17))*(1-(1-hazardBound G))⁻¹ := by
    rw [sub_sub_cancel,← div_eq_mul_inv,hazardBound,← exp_sub,exp_lt_exp]
    linarith [G.np]
  obtain ⟨t,ht⟩ := ((h.mul_left (exp (-(2*G.n/10^17)))).tendsto_sum_nat.eventually_const_lt e).exists
  refine ⟨t,lt_of_lt_of_le ht ?_⟩
  rw [budget,sum_range_succ,← mul_sum]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (pow_nonneg (sub_nonneg.mpr hz) _)) (exp_pos _).le

end
end Leiden.ShuffledWait
