module

public import Leiden.CubicAssembly

@[expose] public section

/-! Greedy packing and the cubic Moore bounds, with no girth
hypothesis. Neighbors of labels outside the graph can be empty. -/
namespace Leiden.BallPacking
open Finset Leiden.CubicCuts
noncomputable section

structure Neighborhood where
  nbr : ℕ → SetV
  symmetric : ∀ a b, b ∈ nbr a → a ∈ nbr b
  degree : ∀ a, (nbr a).card ≤ 3

variable (g : Neighborhood)
def reach (a : ℕ) : ℕ → SetV
  | 0 => {a}
  | n+1 => reach a n ∪ (reach a n).biUnion g.nbr

def frontier (a n : ℕ) := reach g a (n+1) \ reach g a n
theorem grow (a n : ℕ) : reach g a n ⊆ reach g a (n+1) := by
  rw [reach]; exact subset_union_left

theorem center (a n : ℕ) : a ∈ reach g a n := by
  induction n with
  | zero => simp [reach]
  | succ n ih => exact grow g a n ih

theorem extend {a n b c : ℕ} (hb : b ∈ reach g a n) (hc : c ∈ g.nbr b) :
    c ∈ reach g a (n+1) := by
  rw [reach]; exact mem_union_right _ (mem_biUnion.mpr ⟨_,hb,hc⟩)

theorem parent {a n c : ℕ} (h : c ∈ frontier g a n) :
    ∃ b ∈ reach g a n, c ∈ g.nbr b := by
  obtain ⟨hc,hc'⟩ := mem_sdiff.mp h
  rw [reach] at hc
  exact mem_biUnion.mp ((mem_union.mp hc).resolve_left hc')

theorem growth (a n : ℕ) : (frontier g a (n+1)).card ≤ (frontier g a n).card*2 := by
  let next := fun b => g.nbr b \ reach g a n
  have cap (b) (hb : b ∈ frontier g a n) : (next b).card ≤ 2 := by
    obtain ⟨x,hx,he⟩ := parent g hb
    have sub : next b ⊆ (g.nbr b).erase x := by
      intro c hc
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hc
      exact mem_erase.mpr ⟨by rintro rfl;contradiction,h1⟩
    apply (card_le_card sub).trans
    rw [card_erase_of_mem (g.symmetric _ _ he)]
    have := g.degree b
    omega
  have sub : frontier g a (n+1) ⊆ (frontier g a n).biUnion next := by
    intro c hc
    obtain ⟨b,hb,he⟩ := parent g hc
    have hn := (mem_sdiff.mp hc).2
    exact mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨hb,fun h => hn (extend g h he)⟩,
      mem_sdiff.mpr ⟨he,fun h => hn (grow g _ _ h)⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum cap

theorem moore (a : ℕ) : (reach g a 2).card ≤ 10 ∧ (reach g a 4).card ≤ 46 := by
  have b : (frontier g a 0).card ≤ 3 := by
    apply le_trans _ (g.degree a)
    exact card_le_card fun x hx => by
      obtain ⟨y,hy,he⟩ := parent g hx
      simp [reach] at hy
      exact hy ▸ he
  have eq (n : ℕ) : (reach g a (n+1)).card = (reach g a n).card + (frontier g a n).card := by
    unfold frontier
    rw [card_sdiff_of_subset (grow g a n)]
    have := card_le_card (grow g a n)
    omega
  have z : (reach g a 0).card = 1 := by simp [reach]
  have e0 := eq 0
  have e1 := eq 1
  have e2 := eq 2
  have e3 := eq 3
  have h1 := growth g a 0
  have h2 := growth g a 1
  have h3 := growth g a 2
  norm_num at e0 e1 e2 e3 h1 h2 h3
  omega

theorem back {a b x n : ℕ} (h : x ∈ reach g a n) (k : ℕ) (hx : x ∈ reach g b k) :
    a ∈ reach g b (k+n) := by
  induction n generalizing x k with
  | zero =>
    simp [reach] at h
    simpa [h] using hx
  | succ n ih =>
    rw [show k+n.succ = k+1+n by omega]
    rw [reach] at h
    rcases mem_union.mp h with h|h
    · exact ih h _ (grow g _ _ hx)
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp h
    exact ih hy _ (extend g hx (g.symmetric _ _ he))

def Separate (S : SetV) := ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
    Disjoint (reach g a 2) (reach g b 2)

theorem packing (M : SetV) :
    ∃ P ⊆ M, Separate g P ∧ M ⊆ P.biUnion (fun a => reach g a 4) := by
  classical
  let pool := M.powerset.filter (Separate g)
  have ne : pool.Nonempty := ⟨∅,by simp [pool,Separate]⟩
  obtain ⟨P,hP,best⟩ := exists_max_image pool Finset.card ne
  obtain ⟨hp,sep⟩ := mem_filter.mp hP
  have sub := mem_powerset.mp hp
  refine ⟨P,sub,sep,?_⟩
  intro a ha
  by_contra h
  have far (b) (hb : b ∈ P) : Disjoint (reach g a 2) (reach g b 2) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact h (mem_biUnion.mpr ⟨b,hb,back g hx 2 hy⟩)
  have out : a ∉ P := fun hP => h (mem_biUnion.mpr ⟨a,hP,center g a 4⟩)
  have valid : Separate g (insert a P) := by
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl|hx0 <;> rcases mem_insert.mp hy with rfl|hy0
    · contradiction
    · exact far y hy0
    · exact (far x hx0).symm
    · exact sep x hx0 y hy0 hxy
  have he := best (insert a P) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset ha sub),valid⟩)
  rw [card_insert_of_notMem out] at he
  omega
end
end Leiden.BallPacking
