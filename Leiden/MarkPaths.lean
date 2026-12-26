module

public import Leiden.SideFamily

@[expose] public section

/-! Disjoint arms of length L going in the two directions from a
marked vertex. A direction either sees a crossing or uses up L
distinct exceptional vertices. -/
namespace Leiden.MarkPaths
open Finset Leiden.CubicCuts
noncomputable section

abbrev Arm := ℕ × Bool
abbrev Walk := Arm → ℕ → ℕ
def starts (M : SetV) := M ×ˢ (univ : Finset Bool)
def walks (M : SetV) (L : ℕ) := starts M ×ˢ range L
def cuts (M : SetV) (L : ℕ) (path : Walk) (X : SetV) :=
  (walks M L).filter (fun z => ¬(path z.1 z.2 ∈ X ↔ path z.1 (z.2+1) ∈ X))

structure Arms (V M : SetV) (L : ℕ) where
  path : Walk
  start : ∀ z ∈ starts M, path z 0 = z.1
  inside : ∀ z ∈ walks M L, path z.1 (z.2+1) ∈ V
  inj : Set.InjOn (fun z : Arm × ℕ => path z.1 (z.2+1)) (walks M L)

variable {V M D X : SetV} {L : ℕ} (a : Arms V M L)

theorem constant_arm {u : Arm} (hu : u ∈ starts M)
    (clear : u ∉ (cuts M L a.path X).image Prod.fst) {j : ℕ} (hj : j ≤ L) :
    a.path u j ∈ X ↔ u.1 ∈ X := by
  induction j with
  | zero => rw [a.start u hu]
  | succ j ih =>
    have e : a.path u j ∈ X ↔ a.path u (j+1) ∈ X := by
      by_contra h
      exact clear (mem_image.mpr ⟨(u,j),mem_filter.mpr
        ⟨mem_product.mpr ⟨hu,mem_range.mpr hj⟩,h⟩,rfl⟩)
    exact e.symm.trans (ih (by omega))

theorem count (hd : D = V ∩ X ∨ D = V \ X) :
    (2*(D ∩ M).card)*L ≤ (cuts M L a.path X).card*L + D.card := by
  let T := starts (D ∩ M)
  let B := (cuts M L a.path X).image Prod.fst
  let W := (T \ B) ×ˢ range L
  let f := fun z : Arm × ℕ => a.path z.1 (z.2+1)
  have sub : W ⊆ walks M L := by
    intro z hz
    obtain ⟨ht,hj⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨mem_product.mpr
      ⟨(mem_inter.mp (mem_product.mp (mem_sdiff.mp ht).1).1).2,mem_univ _⟩,hj⟩
  have map : Set.MapsTo f W D := by
    intro z hz
    have hall := sub hz
    obtain ⟨ht,hj⟩ := mem_product.mp hz
    obtain ⟨hD,_⟩ := mem_inter.mp (mem_product.mp (mem_sdiff.mp ht).1).1
    have he := constant_arm a (mem_product.mp hall).1 (X:=X) (mem_sdiff.mp ht).2
      (j:=z.2+1) (mem_range.mp hj)
    have hv := a.inside z hall
    change a.path z.1 (z.2+1) ∈ D
    rcases hd with e|e <;> simp only [e,mem_inter,mem_sdiff,hv,he,true_and] at hD ⊢ <;> tauto
  have good := card_le_card_of_injOn f map (a.inj.mono sub)
  simp only [W,card_product,card_range] at good
  have bad : T.card ≤ B.card+(T \ B).card := by
    have h : T ⊆ B ∪ (T \ B) := by
      intro v hv; by_cases hb : v ∈ B <;> simp [hb,hv]
    exact (card_le_card h).trans (card_union_le _ _)
  have eq : T.card = 2*(D ∩ M).card := by simp [T,starts,mul_comm]
  rw [← eq]
  apply (Nat.mul_le_mul_right L bad).trans
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ card_image_le) good

theorem spacing (a : Arms V M 240000) (hd : D = V ∩ X ∨ D = V \ X)
    {c : ℝ} (bound : ((cuts M 240000 a.path X).card:ℝ) ≤ c) :
    2*((D ∩ M).card:ℝ) ≤ c + D.card/240000 := by
  have h : (2*((D ∩ M).card:ℝ))*240000 ≤
      (cuts M 240000 a.path X).card*240000+(D.card:ℝ) := by exact_mod_cast count a hd
  linarith

end
end Leiden.MarkPaths
