module

public import Leiden.Hierarchy
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section

namespace Leiden
noncomputable section
open Finset
open scoped symmDiff
variable {V : Type*} [DecidableEq V]

/-- Every profitable block is close in Hamming distance to the hidden set. -/
theorem close_to_winner {C S B : Finset V} {r : ℝ} {k h : ℕ}
    (hr : 1 ≤ r) (hc : #C = 2*k) (hs : S ∈ C.powersetCard k)
    (hb : B ⊆ C) (hw : wins r k h S B) :
    #(B ∆ S) ≤ 2*h ∧ k < #B+h ∧ #B < k+h := by
  obtain ⟨hsc,hsk⟩ := mem_powersetCard.mp hs
  have hi : #(B ∩ S) ≤ k := hsk ▸ card_le_card inter_subset_right
  have hd : #(B \ S) ≤ k := by
    have he := card_le_card (sdiff_subset_sdiff hb (Subset.refl S))
    rw [card_sdiff_of_subset hsc,hc,hsk] at he
    omega
  obtain ⟨hu,hx⟩ := improvement_shape hr (Nat.cast_nonneg h)
    (Nat.cast_nonneg _) (Nat.cast_le.mpr hi) (Nat.cast_nonneg _) (Nat.cast_le.mpr hd) hw
  have hu' : k < #(B ∩ S)+h := by exact_mod_cast hu
  have hx' : #(B \ S) < h := by exact_mod_cast hx
  have h₁ := card_sdiff_add_card_inter B S
  have h₂ := card_sdiff_add_card_inter S B
  rw [inter_comm S B] at h₂
  have h₃ : #(B ∆ S) ≤ #(B \ S)+#(S \ B) := card_union_le _ _
  omega

def ball (C : Finset V) (m : ℕ) :=
  C.powerset.filter fun A => #A ≤ m

def volume (n m : ℕ) := ∑ j ∈ range (m+1), n.choose j

theorem ball_cap (C : Finset V) (m : ℕ) : #(ball C m) ≤ volume #C m := by
  have hu : ball C m ⊆ (range (m+1)).biUnion (fun j => C.powersetCard j) := by
    intro B hb
    obtain ⟨hs,he⟩ := mem_filter.mp hb
    exact mem_biUnion.mpr ⟨#B,mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨mem_powerset.mp hs, rfl⟩⟩
  apply (card_le_card hu).trans
  apply card_biUnion_le.trans
  simp [volume]

/-- A direct tilt bound on the volume, avoiding entropy asymptotics. -/
theorem volume_bound {n m : ℕ} (hm : m ≤ n) :
    volume n m * 3^(n-m) ≤ 4^n := by
  unfold volume
  rw [sum_mul,show (4:ℕ) = 1+3 by rfl,add_pow]
  simp only [one_pow,one_mul,Nat.cast_id]
  apply le_trans _ (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ hm)))
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

def vicinity (C B : Finset V) (h : ℕ) :=
  (ball C (2*h)).image (fun A => B ∆ A)

def relevant (H : Finset (Finset V)) (k h : ℕ) :=
  (range (2*h)).biUnion (fun i => levelSize H (k-h+i))

theorem count_relevant {C : Finset V} {H : Finset (Finset V)} {k h : ℕ}
    (hk : 0 < k) (hb : 4*h ≤ k) (hc : #C = 2*k) (hn : Nested C H) :
    #(relevant H k h) ≤ 4*h := by
  unfold relevant
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i ∈ range (2*h), 2 := by
      apply sum_le_sum
      intro i _
      have hp := packing hn (k-h+i)
      by_contra! hv
      have hl := Nat.mul_le_mul_right (k-h+i) hv
      simp only [Nat.succ_eq_add_one] at hl
      omega
    _ = _ := by simp; omega

theorem robust_cap {C : Finset V} {H : Finset (Finset V)} {r : ℝ} {k h : ℕ}
    (hr : 1 ≤ r) (hk : 0 < k) (hb : 4*h ≤ k) (hc : #C = 2*k) (hn : Nested C H) :
    #(hits C r k h H) ≤ 4*h * volume (2*k) (2*h) := by
  classical
  have he : hits C r k h H ⊆
      (relevant H k h).biUnion (fun B => vicinity C B h) := by
    intro S hs
    obtain ⟨hs',B,hB,hw⟩ := mem_filter.mp hs
    have hbc := hn.1 B hB
    obtain ⟨h₁,h₂,h₃⟩ := close_to_winner hr hc hs' hbc hw
    have hsc := (mem_powersetCard.mp hs').1
    have hd : B ∆ S ⊆ C := by
      intro x hx
      rcases mem_symmDiff.mp hx with e|e
      · exact hbc e.1
      · exact hsc e.1
    refine mem_biUnion.mpr ⟨B,?_,?_⟩
    · exact mem_biUnion.mpr ⟨#B-(k-h),mem_range.mpr (by omega),
        mem_filter.mpr ⟨hB,by omega⟩⟩
    · exact mem_image.mpr ⟨B ∆ S,mem_filter.mpr ⟨mem_powerset.mpr hd,h₁⟩,
        symmDiff_symmDiff_cancel_left _ _⟩
  apply (card_le_card he).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _B ∈ relevant H k h, volume (2*k) (2*h) := by
      apply sum_le_sum
      intro B _
      unfold vicinity
      apply card_image_le.trans
      simpa [hc] using ball_cap C (2*h)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (count_relevant hk hb hc hn)

theorem robust_escape {Ω : Type*} {Ω₀ : Finset Ω} {p : Ω → ℝ} {C : Finset V}
    {trace : Ω → Finset (Finset V)} {r : ℝ} {k h : ℕ}
    (hr : 1 ≤ r) (hk : 0 < k) (hb : 4*h ≤ k) (hc : #C = 2*k)
    (hp : ∀ w ∈ Ω₀, 0 ≤ p w) (ht : ∑ w ∈ Ω₀, p w = 1)
    (hn : ∀ w ∈ Ω₀, Nested C (trace w)) :
    hazard Ω₀ p C r k h trace ≤
      ((4*h * volume (2*k) (2*h) : ℕ) : ℝ) / (2*k).choose k :=
  hazard_cap hc hp ht (fun w hw => robust_cap hr hk hb hc (hn w hw))

end
end Leiden
