module

public import Leiden.CubicCuts

@[expose] public section
/-! The exact product law on sets of marked centers. A success is
the first of ten priority ranks and the first sampling quarter. -/
namespace Leiden.Mask
open Finset Real Leiden.CubicCuts
noncomputable section

def mass (U S : SetV) :=
  (∏ _i ∈ S, (1/40:ℝ)) * ∏ _i ∈ U \ S, (39/40:ℝ)

theorem nonneg (U S : SetV) : 0 ≤ mass U S := by unfold mass; positivity

theorem total (U : SetV) : ∑ S ∈ U.powerset, mass U S = 1 := by
  unfold mass
  rw [← prod_add]
  norm_num

theorem moment {P U : SetV} (hp : P ⊆ U) :
    ∑ S ∈ U.powerset, mass U S * (1/4:ℝ)^(S ∩ P).card =
      (1-3/160:ℝ)^P.card := by
  let d := fun i => if i ∈ P then (1/4:ℝ) else 1
  have h (S : SetV) : (1/4:ℝ)^(S ∩ P).card = ∏ i ∈ S, d i := by
    have e : S ∩ P = S.filter (fun i => i ∈ P) := by ext; simp
    rw [e, ← prod_const, prod_filter]
  simp_rw [mass, h]
  have e (S : SetV) :
      (∏ _i ∈ S, (1/40:ℝ)) * (∏ _i ∈ U \ S, (39/40:ℝ)) * (∏ i ∈ S, d i) =
      (∏ i ∈ S, (1/40:ℝ)*d i) * (∏ _i ∈ U \ S, (39/40:ℝ)) := by
    rw [prod_mul_distrib, mul_right_comm]
  simp_rw [e]
  rw [← prod_add, ← prod_subset hp (f := fun i => 1/40*d i+39/40)
    (fun i _ hi => by norm_num [d, hi]), ← prod_const]
  exact prod_congr rfl fun i hi => by norm_num [d,hi]

def price (P : SetV) (b : ℝ) (S : SetV) :=
  exp (b/10000*log 4) * (1/4:ℝ)^(S ∩ P).card

theorem markov {P S : SetV} {b : ℝ} (h : ((S ∩ P).card:ℝ) < b/10000) :
    1 ≤ price P b S := by
  unfold price
  rw [one_div,inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
  have l : 0 ≤ log 4 := log_nonneg (by norm_num)
  have h2 := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α:=ℝ) (S ∩ P).card] :
      ((S ∩ P).card : ℝ) ≤ b/10000) l)
  rwa [exp_natCast_mul, exp_log (by norm_num : (0:ℝ) < 4)] at h2

theorem estimate {P U : SetV} {b : ℝ} (hp : P ⊆ U) (hb : 0 ≤ b)
    (pack : b ≤ 50*P.card) :
    ∑ S ∈ U.powerset, mass U S * price P b S ≤ exp (-(9*b/40000)) := by
  unfold price
  simp_rw [mul_left_comm (mass U _) (exp _)]
  rw [← mul_sum, moment hp]
  apply le_trans _ (Leiden.Cubic.rare hb)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (pow_le_pow_left₀ (by norm_num) (one_sub_le_exp_neg (3/160)) P.card).trans
  rw [← exp_natCast_mul, exp_le_exp]
  linarith

def centers (G : Ring) := G.cores.biUnion G.pack

/-- Upper levels may merge or relabel in any order. A later moving
node is a fiber of the composite labels. -/
def Escape (G : Ring) (S : SetV) : Prop :=
  ∃ i ∈ G.cores, ∃ X ⊆ G.core i, ∃ Y, G.dst i Y ∧
    0 < Leiden.General.delta G.w (G.core i) Y X ∧
    (∀ a ∈ S ∩ G.pack i, a ∈ X ↔ G.mate a ∈ X)

open Classical in
def failed (G : Ring) (S : SetV) : ℝ := if Escape G S then 1 else 0

def hazard (G : Ring) := ∑ S ∈ (centers G).powerset, mass (centers G) S * failed G S

theorem cap {G : Ring} (g : Geometry G) :
    hazard G ≤ G.cores.card * exp (-(9*G.b/40000)) := by
  have h (S : SetV) : failed G S ≤ ∑ i ∈ G.cores, price (G.pack i) G.b S := by
    unfold failed
    have nn (i : ℕ) (_ : i ∈ G.cores) : 0 ≤ price (G.pack i) G.b S := by
      unfold price
      positivity
    split
    · next hs =>
      obtain ⟨i,hi,X,hx,Y,hy,hg,lock⟩ := hs
      apply le_trans _ (single_le_sum nn hi)
      have incl : S ∩ G.pack i ⊆ G.pack i := inter_subset_right
      exact markov (obstruction g hi hx hy hg (incl.trans (g.endpoints i hi))
        (fun _ ha => g.targets i hi (incl ha)) ((g.inj i hi).mono incl) lock)
    · exact sum_nonneg nn
  apply (sum_le_sum (fun S _ => mul_le_mul_of_nonneg_left (h S)
    (nonneg (centers G) S)) (s := (centers G).powerset)).trans
  simp_rw [mul_sum]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => estimate (subset_biUnion_of_mem (s:=G.cores) G.pack hi)
    G.bp.le (g.enough i hi)
end
end Leiden.Mask
