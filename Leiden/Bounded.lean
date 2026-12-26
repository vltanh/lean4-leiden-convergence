module

public import Leiden.Modularity

@[expose] public section

namespace Leiden.Modularity
open Finset
noncomputable section

/-- S is the total degree of the hub side (including seeds), B that of
the other parent. A has volume S+d*t. J counts the edges to B. -/
def base (S B J d t M : ℝ) := J-4*t-S*(B-d*t)/M
def take (S B J d t M x : ℝ) :=
  gain J (4*(t-x)) (S+d*x) (S+d*t) B M

theorem take_identity (S B J d t M x : ℝ) :
    take S B J d t M x =
    base S B J d t M + x*(4-d*(S+B-d*t)/M) - (d*x)^2/M := by
  unfold take base gain
  ring

theorem planted (S B J d t M : ℝ) : take S B J d t M 0 = base S B J d t M := by
  rw [take_identity]
  ring

/-- Empty destination or B when moving tips alone. -/
theorem tips_alone {S d z M t x : ℝ} (hm : 0 < M) (hd : 0 ≤ d)
    (hz : 0 ≤ z) (hx : 0 ≤ x) (hf : d*(S+d*t) ≤ 28/10*M) :
    gain 0 (4*x) (d*x) (S+d*t) z M ≤ -12/10*x := by
  unfold gain
  have h : d*(S+d*t-z-d*x) ≤ 28/10*M := by
    nlinarith [mul_nonneg hd hz,mul_nonneg (sq_nonneg d) hx]
  rw [← le_sub_iff_add_le', div_le_iff₀ hm]
  linarith [mul_le_mul_of_nonneg_left h hx]

theorem split_full {S d M t x : ℝ} (hm : 0 < M)
    (hx : x ≤ t) (hf : d*(S+d*t) ≤ 28/10*M) :
    gain 0 (4*(t-x)) (S+d*x) (S+d*t) 0 M ≤ -12/10*(t-x) := by
  unfold gain
  rw [← le_sub_iff_add_le', div_le_iff₀ hm]
  have h : d*(S+d*x) ≤ 28/10*M := by
    nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg d)]
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx)]

theorem forward {S B J d M t x : ℝ} (hm : 0 < M) (hx : 0 ≤ x)
    (hb : base S B J d t M ≤ t/50)
    (hf : 45/10 ≤ d*(S+B-d*t)/M) :
    take S B J d t M x ≤ t/50-5/10*x := by
  rw [take_identity]
  linarith [div_nonneg (sq_nonneg (d*x)) hm.le,mul_le_mul_of_nonneg_left hf hx]

theorem reverse {S B J d M t : ℝ} (hm : 0 < M) (ht : 0 < t)
    (hb : base S B J d t M ≤ t/50)
    (hf : 45/10 ≤ d*(S+B-d*t)/M) :
    gain J 0 B B (S+d*t) M < 0 := by
  have h := forward hm ht.le hb hf
  rw [show gain J 0 B B (S+d*t) M = take S B J d t M t by
        unfold gain take; unfold gain; ring]
  linarith

/-- Relating a block witness to the first refinement. A tip outside
the move in a nonsingleton block needs an incident hub outside it. -/
theorem charge {T H : Type*} [DecidableEq H]
    (F : Finset T) (U : Finset H) (a : T → H) (L : ℕ)
    (ha : ∀ i ∈ F, a i ∈ U)
    (hb : ∀ j ∈ U, #(F.filter fun i => a i = j) ≤ 4*L) :
    #F ≤ 4*L*#U := by
  classical
  have h := sum_le_sum hb
  rw [sum_const,smul_eq_mul,mul_comm (#U)] at h
  simpa [sum_card_fiberwise_eq_card_filter, filter_true_of_mem ha] using h

/-- Certificate of at least 90% stays, including rounding errors. -/
theorem necessary {S B J d M t x g h e stayed : ℝ}
    (hm : 0 < M) (hx : 0 ≤ x) (hh : 0 ≤ h) (he : 0 ≤ e)
    (hb : base S B J d t M ≤ t/50)
    (hf : 45/10 ≤ d*(S+B-d*t)/M)
    (hr : g ≤ take S B J d t M x - 1700*h - 3*e/2)
    (hg : 0 < g) (hc : t ≤ stayed + x + 4*120*h) :
    9*t < 10*stayed := by
  have hs := forward hm hx hb hf
  linarith only [hs,hr,hg,hc,he,hx,hh]

/-- In a partition of a parent, a singleton tip touches at most four
blocks with total score at least 4 - 2.8, so at least one offers 1/4. -/
theorem attractive {I : Type*} (F : Finset I) (a : I → ℝ)
    (hc : #F ≤ 4) (hs : 4-28/10 ≤ ∑ i ∈ F, a i) :
    ∃ i ∈ F, 1/4 ≤ a i := by
  by_contra! h
  have hu := sum_le_sum (s:=F) (g:=fun _ => (1/4:ℝ)) (fun i hi => (h i hi).le)
  rw [sum_const,nsmul_eq_mul] at hu
  have h' : (#F:ℝ) ≤ 4 := by exact_mod_cast hc
  linarith

end
end Leiden.Modularity
