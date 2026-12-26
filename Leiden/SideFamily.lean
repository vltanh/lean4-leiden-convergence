module

public import Leiden.SideCuts

@[expose] public section

/-! Generate both sides at the path length in the cubic theorem.
One unit has 2^103 chunks per side and 2^108 outgoing slots. -/
namespace Leiden.SideFamily
open Finset Leiden.PortPlacement Leiden.ChunkExpansion Leiden.SideCuts Leiden.SwitchingLaw
noncomputable section

variable {A V : Type} [Fintype A] [DecidableEq A] [DecidableEq V]
omit [DecidableEq A] in
theorem adj_sym (d : Plan A V) (p : Perm A) (u v : V) (h : u ∈ adj d p v) :
    v ∈ adj d p u := by
  simp only [adj,mem_union,mem_image,fiber,mem_filter,mem_univ,true_and] at h ⊢
  rcases h with (h|⟨i,h1,h2⟩)|⟨i,h1,h2⟩
  · exact .inl (.inl (d.sym _ _ h))
  · exact .inr ⟨i,h2,h1⟩
  · exact .inl (.inr ⟨i,h2,h1⟩)

abbrev Ch (V : Type) := V × Fin (2^103)
abbrev Index (V : Type) := Slot (Ch V)
def unitOf (a : Index V) := a.1.1
variable [Fintype V]

theorem product_count (n : ℕ) (u : V) :
    (fiber (fun a : (V × Fin n) × Fin 32 => a.1.1) u).card ≤ n*32 := by
  let s := (({u} : Finset V) ×ˢ (univ : Finset (Fin n))) ×ˢ (univ : Finset (Fin 32))
  have h : fiber (fun a : (V × Fin n) × Fin 32 => a.1.1) u ⊆ s := by
    rintro ⟨⟨v,i⟩,j⟩ ha
    simpa [fiber,s,eq_comm] using ha
  apply (card_le_card h).trans
  simp [s]

theorem multiplicity (u : V) : (fiber unitOf u).card ≤ 2^108 :=
  (product_count (2^103) u).trans (by norm_num)

/-- An exclusion graph can already contain the path ends, all
crossings and the entire heap. -/
structure Prior (V : Type) [DecidableEq V] (b : ℕ) where
  F : V → Finset V
  loops : ∀ u, u ∈ F u
  sym : ∀ u v, u ∈ F v → v ∈ F u
  degree : ∀ u, (F u).card ≤ b

def make {b : ℕ} (pre : Prior V b) (cap : b ≤ 3*2^110)
    (size : 70*2^110 ≤ Fintype.card V) : Plan (Index V) V where
  L := unitOf
  R := unitOf
  F := pre.F
  loops := pre.loops
  sym := pre.sym
  b := b
  r := 2^108
  degree := pre.degree
  left := multiplicity
  right := multiplicity
  size := by
    simp only [Index,Slot,Ch,Fintype.card_prod,Fintype.card_fin]
    linarith only [cap, size]

def Suitable (F : V → Finset V) (p : Perm (Index V)) :=
  (∀ i, unitOf (p i) ∉ F (unitOf i)) ∧
  (∀ i j, i ≠ j → ¬Same (unitOf i) (unitOf (p i)) (unitOf j) (unitOf (p j))) ∧
  Expands p ∧ ∀ X : Vertex (Ch V) → Bool,
    min (shore X true).card (shore X false).card ≤ 30000*boundary p X

theorem side_exists {b : ℕ} (pre : Prior V b) (cap : b ≤ 3*2^110)
    (size : 70*2^110 ≤ Fintype.card V) :
    ∃ p, Suitable pre.F p := by
  obtain ⟨p,hp,e⟩ := exists_expander (make pre cap size)
  exact ⟨p,fun i => (hp i).1,fun i => (hp i).2,e,fun X => vertex_expansion X e⟩

theorem two_sides (pre : Prior V (2*2^110))
    (size : 70*2^110 ≤ Fintype.card V) :
    ∃ p q, Suitable pre.F p ∧ Suitable pre.F q ∧
      ∀ i j, ¬Same (unitOf i) (unitOf (p i)) (unitOf j) (unitOf (q j)) := by
  let d := make pre (by norm_num) size
  obtain ⟨p,hp⟩ := side_exists pre (by norm_num) size
  let next : Prior V (3*2^110) := {
    F := adj d p
    loops := fun u => mem_union_left _ (mem_union_left _ (pre.loops u))
    sym := adj_sym d p
    degree := fun u => (adj_cap d p u).trans (by norm_num [d,make]) }
  obtain ⟨q,hq⟩ := side_exists next (by norm_num) size
  have new (j) := fresh_of_not_adj d p (a:=unitOf j) (b:=unitOf (q j)) (hq.1 j)
  exact ⟨p,q,hp,⟨fun j => (new j).1,hq.2⟩,fun i j e => (new j).2 i (reverse e)⟩

theorem unbounded (m : ℕ) :
    ∃ g : ℕ, m ≤ g ∧ ∀ pre : Prior (Fin (2^104*g)) (2*2^110),
      ∃ p q, Suitable pre.F p ∧ Suitable pre.F q ∧
        ∀ i j, ¬Same (unitOf i) (unitOf (p i)) (unitOf j) (unitOf (q j)) := by
  refine ⟨m+4480,by omega,fun pre => two_sides pre ?_⟩
  rw [Fintype.card_fin]
  omega
end
end Leiden.SideFamily
