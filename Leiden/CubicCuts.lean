module

public import Leiden.Cubic

@[expose] public section
/-! A finite cut certificate on the original vertices. Every destination,
including a fresh community, is tested with the modularity pair score. -/
namespace Leiden.CubicCuts
open Finset Leiden.General Leiden.Modularity
noncomputable section

abbrev SetV := Finset ℕ

structure Ring where
  edge : ℕ → ℕ → ℝ
  n : ℝ
  b : ℝ
  cores : SetV
  left : ℕ → SetV
  right : ℕ → SetV
  pack : ℕ → SetV
  mate : ℕ → ℕ
  np : 0 < n
  bp : 0 < b

def Ring.core (G : Ring) (i : ℕ) := G.left i ∪ G.right i
def Ring.dst (G : Ring) (i : ℕ) (Y : SetV) :=
  Y = ∅ ∨ ∃ j ∈ G.cores, i ≠ j ∧ Y = G.core j

def Ring.w (G : Ring) := reward G.edge (fun _ => 3) (3*G.n)
def border (G : Ring) (i : ℕ) (X : SetV) :=
  interaction G.edge X (G.core i \ X)
def nullCut (G : Ring) (i : ℕ) (X : SetV) :=
  3 * X.card * ((G.core i).card - (X.card:ℝ)) / G.n

def errors (A B X : SetV) := A \ X ∪ (B ∩ X)
def aligns (G : Ring) (i : ℕ) (X : SetV) :=
  (G.left i ∩ X).card ≤ (G.left i \ X).card ∧
    (G.right i ∩ X).card ≤ (G.right i \ X).card ∨
  (G.left i \ X).card ≤ (G.left i ∩ X).card ∧
    (G.right i \ X).card ≤ (G.right i ∩ X).card

/-- These are checks on sets, edges and sizes, independent of runs.
The two cut estimates use the same-side and opposite-side rounding
arguments. The second is symmetric in the two colors. -/
structure Geometry (G : Ring) : Prop where
  nonempty : G.cores.Nonempty
  size : ∀ i ∈ G.cores, G.b ≤ (G.left i).card
  disjoint : ∀ i ∈ G.cores, Disjoint (G.left i) (G.right i)
  endpoints : ∀ i ∈ G.cores, G.pack i ⊆ G.left i
  targets : ∀ i ∈ G.cores, Set.MapsTo G.mate (G.pack i) (G.right i)
  inj : ∀ i ∈ G.cores, Set.InjOn G.mate (G.pack i)
  enough : ∀ i ∈ G.cores, G.b ≤ 50*(G.pack i).card
  links : ∀ i ∈ G.cores, border G i (G.left i) = G.b
  split : ∀ i ∈ G.cores, G.b < nullCut G i (G.left i)
  external : ∀ i ∈ G.cores, ∀ X ⊆ G.core i, ∀ Y, G.dst i Y →
    interaction G.edge X Y ≤ 1
  whole : ∀ i ∈ G.cores, ∀ j ∈ G.cores, i ≠ j →
    G.n ≤ 3*(G.core i).card*(G.core j).card
  same : ∀ i ∈ G.cores, ∀ X ⊆ G.core i, X ≠ ∅ → X ≠ G.core i →
    aligns G i X → 2 ≤ border G i X ∧ 2*nullCut G i X ≤ border G i X
  opposite : ∀ i ∈ G.cores, ∀ X ⊆ G.core i, ¬aligns G i X →
    ∃ A B, ((A = G.left i ∧ B = G.right i) ∨ (A = G.right i ∧ B = G.left i)) ∧
      G.b + (errors A B X).card/90000 ≤ border G i X
  tuning : ∀ i ∈ G.cores, ∀ X ⊆ G.core i,
    90000*(nullCut G i X-G.b+1) < G.b/10000

variable {G : Ring} {i : ℕ} {X Y : SetV}

theorem identity (G : Ring) (i : ℕ) (X Y : SetV) (hx : X ⊆ G.core i) :
    delta G.w (G.core i) Y X = interaction G.edge X Y - border G i X +
      nullCut G i X - 3*X.card*Y.card/G.n := by
  unfold Ring.w border nullCut
  rw [move _ _ _ _ _ _ hx]
  simp only [gain, sum_const, nsmul_eq_mul]
  ring

theorem missed (g : Geometry G) :
    ∃ i ∈ G.cores, ∃ X ⊆ G.core i, 0 < delta G.w (G.core i) ∅ X := by
  obtain ⟨i,hi⟩ := g.nonempty
  have hs : G.left i ⊆ G.core i := subset_union_left
  refine ⟨i,hi,G.left i,hs,?_⟩
  rw [identity _ _ _ _ hs, g.links i hi]
  simp [interaction, g.split i hi]

theorem shape (g : Geometry G) (hi : i ∈ G.cores) (hx : X ⊆ G.core i)
    (hy : G.dst i Y) (hg : 0 < delta G.w (G.core i) Y X) :
    ∃ A B, ((A = G.left i ∧ B = G.right i) ∨ (A = G.right i ∧ B = G.left i)) ∧
      ((errors A B X).card : ℝ) < G.b/10000 := by
  have h0 : X ≠ ∅ := by
    rintro rfl
    simp [delta,interaction] at hg
  rw [identity _ _ _ _ hx] at hg
  have he := g.external i hi X hx Y hy
  have np := G.np
  have hw : X ≠ G.core i := by
    rintro rfl
    have h1 : border G i (G.core i) = 0 := by simp [border,interaction]
    have h2 : nullCut G i (G.core i) = 0 := by simp [nullCut]
    rcases hy with rfl|⟨j,hj,hij,rfl⟩
    · simp [interaction,h1,h2] at hg
    · have hm : 1 ≤ 3*((G.core i).card : ℝ)*(G.core j).card/G.n := by
        rw [le_div_iff₀ np,one_mul]
        exact g.whole i hi j hj hij
      linarith
  have ha : 0 ≤ 3*(X.card:ℝ)*Y.card/G.n := by positivity
  by_cases hs : aligns G i X
  · obtain ⟨h1,h2⟩ := g.same i hi X hx h0 hw hs
    linarith
  obtain ⟨A,B,h,hc⟩ := g.opposite i hi X hx hs
  exact ⟨A,B,h,by linarith [g.tuning i hi X hx]⟩

/-- Each unbroken transverse pair pays for a distinct exceptional vertex. -/
theorem charge {L R P : SetV} {f : ℕ → ℕ}
    (hd : Disjoint L R) (hl : P ⊆ L) (hr : Set.MapsTo f P R)
    (hf : Set.InjOn f P) (locked : ∀ a ∈ P, a ∈ X ↔ f a ∈ X) :
    ∀ A B, (A = L ∧ B = R ∨ A = R ∧ B = L) → P.card ≤ (errors A B X).card := by
  intro A B h
  have hdis (a) (ha : a ∈ P) (b) (hb : b ∈ P) : a ≠ f b :=
    fun e => disjoint_left.mp hd (hl ha) (e.symm ▸ hr hb)
  have inj (p : ℕ → Prop) [DecidablePred p] :
      Set.InjOn (fun a => if p a then f a else a) P := by
    intro a ha b hb e
    dsimp at e
    split_ifs at e
    · exact hf ha hb e
    · exact (hdis b hb a ha e.symm).elim
    · exact (hdis a ha b hb e).elim
    · exact e
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply Leiden.Cubic.pair_injection P _ _ (inj (fun a => a ∈ X))
    intro a ha
    split
    · next h => exact mem_union_right _ (mem_inter.mpr ⟨hr ha,(locked a ha).mp h⟩)
    · next h => exact mem_union_left _ (mem_sdiff.mpr ⟨hl ha,h⟩)
  · apply Leiden.Cubic.pair_injection P _ _ (inj (fun a => a ∉ X))
    intro a ha
    split
    · next h => exact mem_union_left _ (mem_sdiff.mpr ⟨hr ha,mt (locked a ha).mpr h⟩)
    · next h => exact mem_union_right _ (mem_inter.mpr ⟨hl ha,not_not.mp h⟩)

theorem obstruction (g : Geometry G) (hi : i ∈ G.cores) (hx : X ⊆ G.core i)
    (hy : G.dst i Y) (hg : 0 < delta G.w (G.core i) Y X)
    {P : SetV} {f : ℕ → ℕ} (hl : P ⊆ G.left i) (hr : Set.MapsTo f P (G.right i))
    (hf : Set.InjOn f P) (locked : ∀ a ∈ P, a ∈ X ↔ f a ∈ X) :
    (P.card:ℝ) < G.b/10000 := by
  obtain ⟨A,B,h,hsmall⟩ := shape g hi hx hy hg
  exact lt_of_le_of_lt (Nat.cast_le.mpr (charge (g.disjoint i hi) hl hr hf locked A B h)) hsmall

end
end Leiden.CubicCuts
