module

public import Leiden.BallPacking

@[expose] public section

/-! Construct the padded population, including an injection on the
actual graph vertices. Dummy positions need no ordering assumptions. -/
namespace Leiden.PadSlots
open Finset Leiden.CubicCuts Leiden.Mask Leiden.RefineTrace Leiden.BallTrace
  Leiden.ActualScan Leiden.Shuffle Leiden.BallPacking
noncomputable section
open scoped Classical

theorem slot_map (V : SetV) {a : ℕ} (ha : a ∈ V) (hv : V.card ≤ 10) :
    ∃ f : ℕ → Fin 10, Set.InjOn f V ∧ f a = 0 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=↥V) (β:=Fin 10) (by simpa using hv)
  let p := Equiv.swap (e ⟨a,ha⟩) 0
  refine ⟨fun x => if h : x ∈ V then p (e ⟨x,h⟩) else 0,?_,by simp [ha,p]⟩
  intro x hx y hy he
  change x ∈ V at hx
  change y ∈ V at hy
  simp only [dite_eq_left hx,dite_eq_left hy] at he
  exact congrArg Subtype.val (e.injective (p.injective he))

theorem allocate {S : SetV} (V : SetV) (B : ↥S → SetV)
    (cen : ∀ i : ↥S, i.val ∈ B i) (cap : ∀ i, (B i).card ≤ 10)
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    ∃ code : ℕ → Pop S (V.card+1), Set.InjOn code V ∧
      (∀ a : ↥S, code a.val = .inl (a,0)) ∧
      ∀ a, ∀ x ∈ B a, ∃ j, code x = .inl (a,j) := by
  choose f hf h0 using fun a => slot_map (B a) (cen a) (cap a)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=↥V) (β:=Fin (V.card+1))
    (by simp)
  let other := fun x => if h : x ∈ V then e ⟨x,h⟩ else 0
  let code : ℕ → Pop S (V.card+1) := fun x =>
    if h : ∃ i, x ∈ B i then .inl (h.choose,f h.choose x) else .inr (other x)
  have localEq (a) (x) (hx : x ∈ B a) : code x = .inl (a,f a x) := by
    have he : ∃ i, x ∈ B i := ⟨a,hx⟩
    have h : he.choose = a := by
      by_contra ne
      exact disjoint_left.mp (disj _ _ ne) he.choose_spec hx
    simp only [code,dite_eq_left he,h]
  refine ⟨code,?_,fun a => by rw [localEq _ _ (cen a),h0],fun a x hx => ⟨_,localEq a x hx⟩⟩
  intro x hx y hy eq
  change x ∈ V at hx
  change y ∈ V at hy
  by_cases ax : ∃ i, x ∈ B i
  · obtain ⟨i,hi⟩ := ax
    rw [localEq _ _ hi] at eq
    by_cases ay : ∃ i, y ∈ B i
    · obtain ⟨j,hj⟩ := ay
      rw [localEq _ _ hj] at eq
      obtain ⟨e1,e2⟩ := Prod.mk.inj (Sum.inl.inj eq)
      subst j
      exact hf i hi hj e2
    · simp only [code,dite_eq_right ay] at eq; contradiction
  · by_cases ay : ∃ i, y ∈ B i
    · simp only [code,dite_eq_right ax,dite_eq_left ay] at eq; contradiction
    · simp only [code,dite_eq_right ax,dite_eq_right ay,other,dite_eq_left hx,dite_eq_left hy] at eq
      exact congrArg Subtype.val (e.injective (Sum.inr.inj eq))

variable {G : Ring} {d : ℕ}
def vertices (G : Ring) := G.cores.biUnion G.core

structure Cubic (G : Ring) where
  g : Neighborhood
  adj : ∀ x y, Adj G x y ↔ y ∈ g.nbr x
  simple : ∀ x y, G.edge x y = 0 ∨ G.edge x y = 1
  parts : ∀ i ∈ G.cores, ∀ j ∈ G.cores, i ≠ j → Disjoint (G.core i) (G.core j)
  edge : ∀ i ∈ G.cores, ∀ a ∈ G.pack i, Adj G a (G.mate a)
  separate : ∀ i ∈ G.cores, Separate g (G.pack i)

theorem radius (s : Cubic G) {a x : ℕ} (h : ball G a x) : x ∈ reach s.g a 2 := by
  obtain ⟨z,hz,hx⟩ := h
  have h1 : z ∈ reach s.g a 1 := by
    rcases hz with rfl|he
    · exact center _ _ _
    · exact extend _ (center _ _ 0) ((s.adj _ _).mp he)
  rcases hx with rfl|he
  · exact grow _ _ _ h1
  · exact extend _ h1 (s.g.symmetric _ _ ((s.adj _ _).mp he))

theorem padded (b : CubicAssembly.Blueprint G d) (s : Cubic G) :
    ∃ p : Padding G ((vertices G).card+1), Set.InjOn p.code (vertices G) := by
  let B := fun a : ↥(centers G) => (reach s.g a.val 2).filter
    (fun x => ∃ i ∈ G.cores, a.val ∈ G.pack i ∧ x ∈ G.core i)
  have cen (a : ↥(centers G)) : a.val ∈ B a := by
    obtain ⟨i,hi,ha⟩ := mem_biUnion.mp a.property
    exact mem_filter.mpr ⟨center _ _ _,i,hi,ha,mem_union_left _ ((CubicAssembly.ports b).endpoints i hi ha)⟩
  have cap (a) : (B a).card ≤ 10 :=
    (card_filter_le _ _).trans (moore s.g _).1
  have disj (a c) (ne : a ≠ c) : Disjoint (B a) (B c) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨h1,i,hi,ha,hx⟩ := mem_filter.mp hx
    obtain ⟨h2,j,hj,hc,hy⟩ := mem_filter.mp hy
    by_cases eq : i = j
    · subst j
      exact disjoint_left.mp (s.separate i hi _ ha _ hc (fun h => ne (Subtype.ext h))) h1 h2
    · exact disjoint_left.mp (s.parts i hi j hj eq) hx hy
  obtain ⟨code,inj,h0,cover⟩ := allocate (vertices G) B cen cap disj
  refine ⟨⟨code,h0,?_,s.simple,s.edge⟩,inj⟩
  intro i hi a ha x hx hb
  exact cover a x (mem_filter.mpr ⟨radius s hb,i,hi,ha,hx⟩)
end
end Leiden.PadSlots
