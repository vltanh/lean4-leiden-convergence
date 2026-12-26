module

public import Leiden.ChunkExpansion

@[expose] public section

/-! A switching argument for simultaneous simplicity, exclusion
of earlier adjacencies, and expansion. Left and right labels may
have different multiplicities. -/
namespace Leiden.PortPlacement
open Finset Leiden.SwitchingLaw Leiden.ChunkExpansion
noncomputable section
open scoped Classical
variable {A U : Type} [Fintype A] [DecidableEq A] [DecidableEq U]

def fiber (f : A → U) (u : U) := univ.filter (fun i => f i = u)

structure Plan (A U : Type) [Fintype A] [DecidableEq U] where
  L : A → U
  R : A → U
  F : U → Finset U
  loops : ∀ u, u ∈ F u
  sym : ∀ u v, u ∈ F v → v ∈ F u
  b : ℕ
  r : ℕ
  degree : ∀ u, (F u).card ≤ b
  left : ∀ u, (fiber L u).card ≤ r
  right : ∀ u, (fiber R u).card ≤ r
  size : 20*(b+2*r)*r ≤ Fintype.card A

variable (d : Plan A U)
def adj (p : Perm A) (u : U) :=
  d.F u ∪ (fiber d.L u).image (d.R ∘ p) ∪ (fiber (d.R ∘ p) u).image d.L

def avoid (p : Perm A) (x : A) :=
  (adj d p (d.L x)).biUnion (fiber (d.R ∘ p)) ∪
  (adj d p (d.R (p x))).biUnion (fiber d.L)

omit [DecidableEq A] in
theorem fiber_cap (p : Perm A) (u : U) : (fiber (d.R ∘ p) u).card ≤ d.r := by
  apply le_trans _ (d.right u)
  apply card_le_card_of_injOn p _ p.injective.injOn
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩

omit [DecidableEq A] in
theorem adj_cap (p : Perm A) (u : U) : (adj d p u).card ≤ d.b+2*d.r := by
  unfold adj
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (d.degree _) (card_image_le.trans (d.left _))))
    (card_image_le.trans (fiber_cap d p _))).trans
  omega

theorem avoid_cap (p : Perm A) (x : A) : 10*(avoid d p x).card ≤ Fintype.card A := by
  have cap (f : A → U) (h : ∀ u, (fiber f u).card ≤ d.r) (v : U) :
      ((adj d p v).biUnion (fiber f)).card ≤ (d.b+2*d.r)*d.r := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun i _ => h i)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (adj_cap d p v)
  have a := (card_union_le _ _).trans (Nat.add_le_add
    (cap _ (fiber_cap d p) (d.L x)) (cap _ d.left (d.R (p x))))
  unfold avoid
  apply le_trans _ d.size
  apply (Nat.mul_le_mul_left 10 a).trans
  exact le_of_eq (by ring)

def Same (a b c e : U) := (a = c ∧ b = e) ∨ (a = e ∧ b = c)
omit [DecidableEq U] in
theorem reverse {a b c e : U} (h : Same a b c e) : Same c e a b := by
  unfold Same at *
  grind

def Fresh (p : Perm A) (a b : U) :=
  b ∉ d.F a ∧ ∀ i, ¬ Same a b (d.L i) (d.R (p i))

def Good (p : Perm A) (i : A) :=
  d.R (p i) ∉ d.F (d.L i) ∧ ∀ j, i ≠ j → ¬Same (d.L i) (d.R (p i)) (d.L j) (d.R (p j))

def Proper (p : Perm A) := ∀ i, d.L i ≠ d.R (p i)
def legal := (univ : Finset (Perm A)).filter (fun p => ∀ i, Good d p i)

omit [DecidableEq A] in
theorem fresh_of_not_adj (p : Perm A) {a b : U} (h : b ∉ adj d p a) : Fresh d p a b := by
  constructor
  · exact fun hf => h (mem_union_left _ (mem_union_left _ hf))
  intro i he
  apply h
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,by simp [fiber],rfl⟩))
  · exact mem_union_right _ (mem_image.mpr ⟨i,by simp [fiber],rfl⟩)

theorem fresh (p : Perm A) {x y : A} (hy : y ∉ avoid d p x) :
    Fresh d p (d.L x) (d.R (p y)) ∧ Fresh d p (d.L y) (d.R (p x)) := by
  constructor
  · apply fresh_of_not_adj
    exact fun h => hy (mem_union_left _ (mem_biUnion.mpr ⟨_,h,by simp [fiber]⟩))
  have h : d.L y ∉ adj d p (d.R (p x)) :=
    fun h => hy (mem_union_right _ (mem_biUnion.mpr ⟨_,h,by simp [fiber]⟩))
  obtain ⟨a,b⟩ := fresh_of_not_adj d p h
  refine ⟨fun he => a (d.sym _ _ he),?_⟩
  intro i hi
  exact b i (by unfold Same at *; grind)

theorem partner (p : Perm A) (x : A) : ∃ y, y ∉ avoid d p x := by
  have key := avoid_cap d p x
  have pos := Fintype.card_pos_iff.mpr (show Nonempty A from ⟨x⟩)
  by_contra! h
  have z : (univ : Finset A) ⊆ avoid d p x := fun i _ => h i
  have e := card_le_card z
  rw [card_univ] at e
  omega

theorem proper_swap (p : Perm A) {x y : A} (hy : y ∉ avoid d p x) (i : A)
    (hi : i = x ∨ d.L i ≠ d.R (p i)) : d.L i ≠ d.R (swapAt p x y i) := by
  obtain ⟨a,b⟩ := fresh d p hy
  by_cases ix : i = x
  · subst i
    simp only [swapAt,Equiv.trans_apply,Equiv.swap_apply_left]
    exact fun e => a.1 (e ▸ d.loops _)
  by_cases iy : i = y
  · subst i
    simp only [swapAt,Equiv.trans_apply,Equiv.swap_apply_right]
    exact fun e => b.1 (e ▸ d.loops _)
  simpa [swapAt,Equiv.swap_apply_of_ne_of_ne ix iy] using hi.resolve_left ix

theorem proper_exists : ∃ p, Proper d p := by
  let score := fun p : Perm A => univ.filter (fun i => d.L i ≠ d.R (p i))
  obtain ⟨p,_,h⟩ := exists_max_image univ (fun p => (score p).card) univ_nonempty
  refine ⟨p,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := partner d p x
  apply (h (swapAt p x y) (mem_univ _)).not_gt
  apply card_lt_card
  apply ssubset_iff.mpr
  refine ⟨x,by simp [score,hx],?_⟩
  intro i hi
  apply mem_filter.mpr
  exact ⟨mem_univ _,proper_swap d p hy i (by simpa [score] using hi)⟩

theorem fresh_good {p : Perm A} (hp : Proper d p) {x y : A}
    (a : Fresh d p (d.L x) (d.R (p y))) : Good d (swapAt p x y) x := by
  simp only [Good,swapAt,Equiv.trans_apply,Equiv.swap_apply_left]
  refine ⟨a.1,?_⟩
  intro j hj
  by_cases jy : j = y
  · subst j
    rw [Equiv.swap_apply_right]
    rintro (⟨e,_⟩|⟨e,_⟩)
    · exact a.2 y (Or.inl ⟨e,rfl⟩)
    · exact hp x e
  rw [Equiv.swap_apply_of_ne_of_ne hj.symm jy]
  exact a.2 j

theorem good_swap {p : Perm A} (hp : Proper d p) {x y : A} (hy : y ∉ avoid d p x)
    (i : A) (hi : i = x ∨ Good d p i) : Good d (swapAt p x y) i := by
  obtain ⟨a,b⟩ := fresh d p hy
  have gx := fresh_good d hp a
  have gy : Good d (swapAt p x y) y := by
    simpa only [swapAt,Equiv.swap_comm y x] using fresh_good d hp b
  by_cases ix : i = x
  · exact ix.symm ▸ gx
  by_cases iy : i = y
  · exact iy.symm ▸ gy
  have qi : swapAt p x y i = p i := by simp [swapAt,Equiv.swap_apply_of_ne_of_ne ix iy]
  obtain ⟨f,g⟩ := hi.resolve_left ix
  refine ⟨by rw [qi];exact f,?_⟩
  intro j hj he
  by_cases jx : j = x
  · subst j; exact gx.2 i (Ne.symm ix) (reverse he)
  by_cases jy : j = y
  · subst j; exact gy.2 i (Ne.symm iy) (reverse he)
  have qj : swapAt p x y j = p j := by simp [swapAt,Equiv.swap_apply_of_ne_of_ne jx jy]
  rw [qi,qj] at he
  exact g j hj he

theorem legal_exists : (legal d).Nonempty := by
  let score := fun p => univ.filter (Good d p)
  let domain := univ.filter (Proper d)
  have ne : domain.Nonempty := by
    obtain ⟨p,hp⟩ := proper_exists d
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  obtain ⟨p,hp,h⟩ := exists_max_image domain (fun p => (score p).card) ne
  have ok := (mem_filter.mp hp).2
  refine ⟨p,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro x
  by_contra hx
  obtain ⟨y,hy⟩ := partner d p x
  have mem : swapAt p x y ∈ domain :=
    mem_filter.mpr ⟨mem_univ _,fun i => proper_swap d p hy i (Or.inr (ok i))⟩
  apply (h _ mem).not_gt
  apply card_lt_card
  apply ssubset_iff.mpr
  refine ⟨x,by simp [score,hx],?_⟩
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,good_swap d ok hy i (by simpa [score] using hi)⟩

theorem rich : Rich (legal d) := by
  refine ⟨legal_exists d,?_⟩
  intro p hp x
  have good := (mem_filter.mp hp).2
  have ok : Proper d p := by
    intro i he
    exact (good i).1 (he ▸ d.loops _)
  have sub : (avoid d p x)ᶜ ⊆ choices (legal d) p x := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact fun i => good_swap d ok (mem_compl.mp hy) i (Or.inr (good i))
  have h := card_le_card sub
  rw [card_compl] at h
  change 9*Fintype.card A ≤ 10*(choices (legal d) p x).card
  have k := avoid_cap d p x
  omega

/-- The only size requirement is the explicit slot bound in Plan.
The exclusion graph can include all previously allocated links. -/
theorem exists_expander {C : Type} [Fintype C] [DecidableEq C] (plan : Plan (Slot C) U) :
    ∃ p, (∀ i, Good plan p i) ∧ Expands p := by
  obtain ⟨p,hp,e⟩ := simultaneous (rich plan)
  exact ⟨p,(mem_filter.mp hp).2,e⟩

end
end Leiden.PortPlacement
