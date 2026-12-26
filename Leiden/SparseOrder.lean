module

public import Leiden.General
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Leiden.Modularity
open Finset
noncomputable section

/-- Among the M possible prefix volumes, at most q have a positive
residue at most q. Multiplication by d need not be a permutation. -/
theorem small_residues (d M q : ℕ) (hm : 0 < M) :
    #((range M).filter fun a => 0 < d*a%M ∧ d*a%M ≤ q) ≤ q := by
  let g := M.gcd d
  let m := M / g
  let b := d / g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left d hm
  have gm : g*m = M := Nat.mul_div_cancel' (Nat.gcd_dvd_left M d)
  have gd : g*b = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right M d)
  have mp : 0 < m := Nat.pos_of_mul_pos_left (gm.symm ▸ hm : 0 < g*m)
  have cop : m.gcd b = 1 := Nat.coprime_div_gcd_div_gcd gp
  have ident (a : ℕ) : d*a%M = g*(b*a%m) := by
    rw [← gd,← gm,mul_assoc,Nat.mul_mod_mul_left]
  let D := (range M).filter fun a => 0 < d*a%M ∧ d*a%M ≤ q
  let f := fun a : ℕ => (a/m, b*a%m)
  let T := range g ×ˢ Icc 1 (q/g)
  have hs : Set.MapsTo f (D : Set ℕ) (T : Set (ℕ × ℕ)) := by
    intro a ha
    change a ∈ (range M).filter (fun a => 0 < d*a%M ∧ d*a%M ≤ q) at ha
    obtain ⟨h,h₁,h₂⟩ := mem_filter.mp ha
    rw [ident] at h₁ h₂
    refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul mp).mpr ?_),
      mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h₁, (Nat.le_div_iff_mul_le gp).mpr ?_⟩⟩
    · rwa [gm,← mem_range]
    · simpa [f,mul_comm] using h₂
  have hi : Set.InjOn f (D : Set ℕ) := by
    intro a _ c _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have h : a%m = c%m := Nat.ModEq.cancel_left_of_coprime cop h₂
    rw [← Nat.mod_add_div a m,h,h₁,Nat.mod_add_div]
  apply (card_le_card_of_injOn f hs hi).trans
  simp only [T,card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.mul_div_le q g

/-- Loss of the next-step order probability is controlled by the
eligible degree sum, not the number of eligible vertices. The two
cases allow many eligible vertices or many small-degree deficits. -/
theorem degree_mass {r δ good bad sum : ℝ} (hd : 0 ≤ δ)
    (hu : δ ≤ 1) (hg₀ : 0 ≤ good) (hg : good ≤ sum)
    (hb : bad*δ ≤ sum) (hs : 3*r/4 ≤ good + bad) :
    r*δ/4 ≤ sum := by
  nlinarith [mul_le_mul_of_nonneg_right hs hd]

/-- A deterministic rank estimate. For a small-deficit threshold q/M
only the final R steps or a union of D small residue sets can qualify. -/
theorem bad_prefixes (M q D : ℕ) (hm : 0 < M) :
    #((range D).biUnion fun i =>
      (range M).filter fun a => 0 < (i+1)*a%M ∧ (i+1)*a%M ≤ q) ≤ D*q := by
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul (range D)
    (fun i => #((range M).filter fun a => 0 < (i+1)*a%M ∧ (i+1)*a%M ≤ q))
    q (fun i _ => small_residues (i+1) M q hm)

theorem gap_rank {i M q R D : ℝ} (hi : 0 < i) (hm : 0 < M)
    (hr : R ≤ i/2) (hd : D*i ≤ 8*M) (hq : 0 ≤ q) (hc : i ≤ R+D*q) :
    (i/(4*M))^2 ≤ q/M := by
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hd hq,
    mul_le_mul_of_nonneg_right hr hi.le, mul_le_mul_of_nonneg_right hc hi.le]

end
end Leiden.Modularity
