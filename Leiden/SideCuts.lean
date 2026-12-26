module

public import Leiden.PortPlacement

@[expose] public section

/-! Lift a directed slot expansion guarantee to a cut on actual
128-vertex paths. Rounding to the first vertex suffices. -/
namespace Leiden.SideCuts
open Finset Leiden.SwitchingLaw Leiden.ChunkExpansion Leiden.PortGeometry
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C]
abbrev Vertex (C : Type) := C × Fin 128
def steps (X : Vertex C → Bool) :=
  (univ : Finset (C × Fin 127)).filter (fun a => X (a.1,a.2.castSucc) ≠ X (a.1,a.2.succ))
def source (a : Slot C) : Vertex C := (a.1,⟨a.2.val+1,by omega⟩)
def target (a : Slot C) : Vertex C := (a.1,⟨a.2.val+33,by omega⟩)
def arcs (p : Perm (Slot C)) (X : Vertex C → Bool) :=
  univ.filter (fun a => X (source a) ≠ X (target (p a)))
def boundary (p : Perm (Slot C)) (X : Vertex C → Bool) :=
  (steps X).card + (arcs p X).card
def shore (X : Vertex C → Bool) (b : Bool) := univ.filter (fun a => X a = b)
def color (X : Vertex C → Bool) (b : Bool) := univ.filter (fun c => X (c,0) = b)
def broken (X : Vertex C → Bool) := (steps X).image Prod.fst

variable (X : Vertex C → Bool)

theorem intact {c : C} (h : c ∉ broken X) (i : Fin 128) : X (c,i) = X (c,0) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    apply Eq.trans _ ih
    by_contra he
    exact h (mem_image.mpr ⟨(c,i),mem_filter.mpr ⟨mem_univ _,Ne.symm he⟩,rfl⟩)

theorem shore_count (b : Bool) :
    (shore X b).card ≤ 128*(color X b).card+128*(broken X).card := by
  let all := (univ : Finset (Fin 128))
  have sub : shore X b ⊆ color X b ×ˢ all ∪ broken X ×ˢ all := by
    rintro ⟨c,i⟩ hi
    by_cases h : c ∈ broken X
    · exact mem_union_right _ (mem_product.mpr ⟨h,mem_univ _⟩)
    exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (intact X h i).symm.trans (mem_filter.mp hi).2⟩,mem_univ _⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  simp [all,mul_comm]

theorem arc_count (p : Perm (Slot C)) (b : Bool) :
    outgoing p (slots (color X b)) ≤ (arcs p X).card+64*(broken X).card := by
  let B := slots (broken X)
  let E := slots (color X b)
  have sub : (E.filter (fun a => p a ∉ E)) ⊆ arcs p X ∪ (B ∪ B.image p.symm) := by
    intro a ha
    obtain ⟨h0,h1⟩ := mem_filter.mp ha
    by_cases l : a.1 ∈ broken X
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨l,mem_univ _⟩))
    by_cases r : (p a).1 ∈ broken X
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨p a,mem_product.mpr ⟨r,mem_univ _⟩,p.symm_apply_apply _⟩))
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro eq
    apply h1
    have he : X (a.1,0) = b := (mem_filter.mp (mem_product.mp h0).1).2
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
    unfold source target at eq
    rw [intact X l, intact X r] at eq
    exact eq.symm.trans he
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_left card_image_le _).trans
  simp [B,slots]; omega

omit [DecidableEq C] in
theorem minority : ∃ b, 2*(color X b).card ≤ Fintype.card C := by
  have h := card_filter_add_card_filter_not (s:=univ) (fun c => X (c,0) = true)
  simp only [card_univ,Bool.not_eq_true] at h
  change (color X true).card + (color X false).card = _ at h
  by_cases he : 2*(color X true).card ≤ Fintype.card C
  · exact ⟨true,he⟩
  · exact ⟨false,by omega⟩

theorem chunks {p : Perm (Slot C)} (h : Expands p) {y c : ℝ}
    (small : ∀ b, y ≤ (shore X b).card) (more : (boundary p X:ℝ) ≤ c) :
    Chunks y c := by
  obtain ⟨b,hb⟩ := minority X
  have step : (broken X).card ≤ (steps X).card := card_image_le
  have ar := (h _ hb).trans (arc_count X p b)
  have v : (shore X b).card ≤ 128*(color X b).card+128*(steps X).card := by
    have := shore_count X b
    omega
  have w : 2*(color X b).card ≤ boundary p X + 128*(steps X).card := by
    unfold boundary; omega
  have e : 128*(steps X).card ≤ 128*boundary p X := by unfold boundary; omega
  refine ⟨⟨(color X b).card,128*(steps X).card,(small b).trans (by exact_mod_cast v),?_,?_⟩,
    (Nat.cast_nonneg _).trans more⟩
  · exact le_trans (by exact_mod_cast e) (mul_le_mul_of_nonneg_left more (by norm_num : (0:ℝ) ≤ 128))
  · exact le_trans (by exact_mod_cast w) (add_le_add_left more _)

theorem vertex_expansion {p : Perm (Slot C)} (h : Expands p) :
    min (shore X true).card (shore X false).card ≤ 30000*boundary p X := by
  let y : ℝ := ↑(min (shore X true).card (shore X false).card)
  have hy : ∀ b, y ≤ (shore X b).card := by
    intro b; unfold y; cases b <;> simp
  have e := side (chunks X h hy (le_refl _))
  have t : y ≤ 30000*(boundary p X:ℝ) := by linarith
  unfold y at t
  exact_mod_cast t

end
end Leiden.SideCuts
