module

public import Leiden.Modularity

@[expose] public section

namespace Leiden.Branching
open Finset

theorem contract {ι : Type*} (U : Finset ι) (d : ι → ℝ)
    {internal external : ℝ} (conn : U.card - (1:ℝ) ≤ internal)
    (handshake : external + 2*internal = ∑ i ∈ U, d i) :
    max (external-2) 0 ≤ ∑ i ∈ U, max (d i-2) 0 := by
  apply max_le
  · have h := sum_le_sum (s:=U) (fun i _ => le_max_left (d i-2) (0:ℝ))
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h
    linarith
  · exact sum_nonneg fun _ _ => le_max_right _ _

theorem neighborhood {p d h e B : ℝ}
    (hb : 1 ≤ B) (hp : p ≤ 2*(B+1)) (hd : d ≤ 2*p+B-1)
    (hh : h ≤ B-1) (he : e ≤ 3*(B-1)) : d ≤ 9*B ∧ p+d+h+e ≤ 17*B := by
  constructor <;> linarith

/-- Average over arbitrary finite histories. No independence is needed. -/
theorem shrink {ι : Type*} (S : Finset ι) (w reduction : ι → ℝ) {r B : ℝ}
    (hr : 0 < r) (hb : 200*B ≤ r)
    (hm : ∑ i ∈ S, w i = 1) (hw : ∀ i ∈ S, 0 ≤ w i)
    (cap : ∀ i ∈ S, reduction i ≤ r)
    (avg : (r-17*B)/10 ≤ ∑ i ∈ S, w i * reduction i) :
    1/24 ≤ ∑ i ∈ S with r/24 ≤ reduction i, w i := by
  rw [sum_filter]
  have h (i) (hi : i ∈ S) : w i * reduction i ≤ w i*(r/24) +
      (if r/24 ≤ reduction i then w i else 0)*r := by
    have h0 := hw i hi
    split
    · nlinarith [cap i hi]
    · next hn => nlinarith
  have hu := sum_le_sum h
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, hm] at hu
  apply le_of_mul_le_mul_right _ hr
  linarith

theorem stay_cost {d β : ℝ}  :
    (1+d)*Real.exp (β*d) ≤ Real.exp ((1+β)*d) := by
  rw [add_mul 1 β, one_mul, Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith [Real.add_one_le_exp d]

end Leiden.Branching
