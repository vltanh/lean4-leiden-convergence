module

public import Leiden.GraphWait

@[expose] public section

/-! The five batches of additional edges can be chosen jointly.
Each assignment preserves the forbidden pairs of its input.
Unused ports are split into any two equal-sized lists on each side. -/
namespace Leiden.PortOverlay
open Finset Leiden.SideFamily Leiden.PortPlacement Leiden.SwitchingLaw
  Leiden.ChunkExpansion Leiden.SideCuts Leiden.CubicAssembly
noncomputable section
open scoped Classical

def D : ℕ := 2^110
variable {A V : Type} [Fintype A] [DecidableEq A] [DecidableEq V]
  {b c : ℕ}

def Batch (pre : Prior V b) (post : Prior V c) (L R : A → V) (p : Perm A) :=
  (∀ u, pre.F u ⊆ post.F u) ∧
  (∀ i, R (p i) ∉ pre.F (L i) ∧ R (p i) ∈ post.F (L i)) ∧
  ∀ i j, i ≠ j → ¬Same (L i) (R (p i)) (L j) (R (p j))

omit [DecidableEq A] in
theorem record (pre : Prior V b) (plan : Plan A V)
    (same : plan.F = pre.F) (bound : plan.b+2*plan.r ≤ c)
    (p : Perm A) (good : ∀ i, Good plan p i) :
    ∃ post : Prior V c, Batch pre post plan.L plan.R p := by
  have sub (u) : pre.F u ⊆ adj plan p u := by
    rw [← same]
    exact subset_union_left.trans subset_union_left
  let post : Prior V c := {
    F := adj plan p
    loops := fun u => sub u (pre.loops u)
    sym := adj_sym plan p
    degree := fun u => (adj_cap plan p u).trans bound }
  refine ⟨post,sub,?_,fun i => (good i).2⟩
  intro i
  rw [← same]
  exact ⟨(good i).1,mem_union_left _ (mem_union_right _
    (mem_image.mpr ⟨i,by simp [fiber],rfl⟩))⟩

structure Free (A V : Type) [Fintype A] [DecidableEq V] where
  L : A → V
  R : A → V
  left : ∀ u, (fiber L u).card ≤ D/2
  right : ∀ u, (fiber R u).card ≤ D/2
  many : 40*D*D ≤ Fintype.card A

theorem fill (pre : Prior V b) (h : b ≤ 3*D) (slots : Free A V) :
    ∃ post : Prior V (b+D), ∃ p, Batch pre post slots.L slots.R p := by
  let plan : Plan A V := ⟨slots.L,slots.R,pre.F,pre.loops,pre.sym,b,D/2,pre.degree,
    slots.left, slots.right, by
      apply le_trans _ slots.many
      unfold D at h ⊢
      norm_num at h ⊢
      linarith only [h]⟩
  obtain ⟨p,hp⟩ := legal_exists plan
  obtain ⟨post,ok⟩ := record (c:=b+D) pre plan rfl (by simp [plan];omega)
    p (mem_filter.mp hp).2
  exact ⟨post,p,ok⟩

variable [Fintype V]
abbrev Across (V : Type) := V × Fin (q-1)
def owner (a : Across V) := a.1

theorem across_count (n : ℕ) (u : V) :
    (fiber (fun a : V × Fin n => a.1) u).card ≤ n := by
  have sub : fiber (fun a : V × Fin n => a.1) u ⊆ ({u}:Finset V) ×ˢ univ := by
    intro a ha
    exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp ha).2,mem_univ _⟩
  apply (card_le_card sub).trans
  simp

theorem crossings (pre : Prior V (D/2)) (size : 70*D ≤ Fintype.card V) :
    ∃ post : Prior V D, ∃ p, Batch pre post owner owner p := by
  let plan : Plan (Across V) V := {
    L := owner
    R := owner
    F := pre.F
    loops := pre.loops
    sym := pre.sym
    b := D/2
    r := q-1
    degree := pre.degree
    left := across_count _
    right := across_count _
    size := by
      simp only [Across,Fintype.card_prod,Fintype.card_fin]
      apply Nat.mul_le_mul_right
      unfold D q at *
      omega }
  obtain ⟨p,hp⟩ := legal_exists plan
  obtain ⟨post,ok⟩ := record (c:=D) pre plan rfl (by norm_num [plan,D,q])
    p (mem_filter.mp hp).2
  exact ⟨post,p,ok⟩

theorem internal (pre : Prior V b) (h : b ≤ 2*D) (size : 70*D ≤ Fintype.card V) :
    ∃ post : Prior V (b+D/2), ∃ p, Batch pre post unitOf unitOf p ∧ Suitable pre.F p := by
  let plan := make pre (by unfold D at h;omega) size
  obtain ⟨p,hp,e⟩ := exists_expander plan
  obtain ⟨post,ok⟩ := record (c:=b+D/2) pre plan rfl (by norm_num [plan,make,D]) p hp
  exact ⟨post,p,ok,fun i => (hp i).1,fun i => (hp i).2,e,fun X => vertex_expansion X e⟩

/-- Starting after the two cycles, the heap and the within-unit
edges, all further unit pairs are fresh across all five batches. -/
theorem overlay {B : Type} [Fintype B] [DecidableEq B]
    (pre : Prior V (D/2)) (size : 70*D ≤ Fintype.card V) (l : Free A V) (r : Free B V) :
    ∃ f : Prior V D, ∃ g : Prior V (D+D/2), ∃ h : Prior V (D+D/2+D/2),
    ∃ j : Prior V (D+D/2+D/2+D), ∃ k : Prior V (D+D/2+D/2+D+D),
    ∃ t p q x y, Batch pre f owner owner t ∧
      Batch f g unitOf unitOf p ∧ Suitable f.F p ∧
      Batch g h unitOf unitOf q ∧ Suitable g.F q ∧
      Batch h j l.L l.R x ∧ Batch j k r.L r.R y := by
  obtain ⟨f,t,ht⟩ := crossings pre size
  obtain ⟨g,p,hp,ep⟩ := internal f (by omega) size
  obtain ⟨h,q,hq,eq⟩ := internal g (by omega) size
  obtain ⟨j,x,hx⟩ := fill h (by omega) l
  obtain ⟨k,y,hy⟩ := fill j (by omega) r
  exact ⟨f,g,h,j,k,t,p,q,x,y,ht,hp,ep,hq,eq,hx,hy⟩

theorem leftover_size {d : ℕ} (depth : 16 ≤ d) (A : Type) [Fintype A]
    (room : D/3*units d ≤ 2*Fintype.card A) : 40*D*D ≤ Fintype.card A := by
  have h : 2^16 ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide) depth
  unfold units cells D at *
  omega

theorem port_budget : D/3 + q + 4*2^104 + 64*(D/128) ≤ D ∧
    128*(D/(128*q)) ≥ 2*240000+3 ∧ Even q := by
  norm_num [D,q]
  exact ⟨3*(2^88-2^44), by norm_num⟩
end
end Leiden.PortOverlay
