module

public import Leiden.HeapGrowth
public import Leiden.RefineTrace
public import Leiden.Delay

@[expose] public section

/-! Finite lower comparison for first hitting time. Outcomes outside
the controlled entry event can succeed immediately. After entry we
allow arbitrary continuations and stop the clock even at the first
strict change. A branch must supply the actual moving fiber for that
change. No escape rate or geometric-tail assumption is an input. -/
namespace Leiden.CubicProcess
open Finset Real Leiden.CubicCuts Leiden.RefineTrace
noncomputable section

/-- The left/right positions at the same offset in a unit are paired.
They are inseparable through arbitrary higher-level maps. -/
structure Units (G : Ring) where
  unit : Labels
  twin : Labels
  targets : ∀ i ∈ G.cores, Set.MapsTo twin (G.left i) (G.right i)
  inj : ∀ i ∈ G.cores, Set.InjOn twin (G.left i)
  same : ∀ i ∈ G.cores, ∀ a ∈ G.left i, unit a = unit (twin a)

variable {G : Ring}

theorem no_change (g : Geometry G) (U : Units G) {i : ℕ} (hi : i ∈ G.cores)
    (layers : List Labels) (label : ℕ) {Y : SetV} (hy : G.dst i Y) :
    Leiden.General.delta G.w (G.core i) Y
      ((G.core i).filter (fun a => higher U.unit layers a = label)) ≤ 0 := by
  by_contra! hp
  have lock (a) (ha : a ∈ G.left i) :
      a ∈ ((G.core i).filter (fun a => higher U.unit layers a = label)) ↔
      U.twin a ∈ ((G.core i).filter (fun a => higher U.unit layers a = label)) := by
    have hl : a ∈ G.core i := mem_union_left _ ha
    have hr : U.twin a ∈ G.core i := mem_union_right _ (U.targets i hi ha)
    have e := through_levels layers U.unit _ _ (U.same i hi a ha)
    simp only [mem_filter,hl,hr,e]
  have hs := obstruction g hi (filter_subset _ _) hy hp (Subset.refl (G.left i))
    (U.targets i hi) (U.inj i hi) lock
  linarith [g.size i hi,G.bp]

/-- Original singleton local moving cannot change an intact core. -/
theorem singleton (g : Geometry G) (big : 200 ≤ G.b) {i : ℕ} (hi : i ∈ G.cores)
    {a : ℕ} (ha : a ∈ G.core i) {Y : SetV} (hy : G.dst i Y) :
    Leiden.General.delta G.w (G.core i) Y {a} ≤ 0 := by
  by_contra! hg
  let P := (G.pack i).filter (fun x => G.mate x ≠ a)
  have sub : P.erase a ⊆ G.pack i := (erase_subset _ _).trans (filter_subset _ _)
  have lock (x) (hx : x ∈ P.erase a) : x ∈ ({a}:SetV) ↔ G.mate x ∈ ({a}:SetV) := by
    obtain ⟨ne,h⟩ := mem_erase.mp hx
    simp [ne,(mem_filter.mp h).2]
  have e := obstruction g hi (singleton_subset_iff.mpr ha) hy hg (sub.trans (g.endpoints i hi))
    (fun _ h => g.targets i hi (sub h)) ((g.inj i hi).mono sub) lock
  have small : ((G.pack i).filter (fun x => ¬G.mate x ≠ a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx',ex⟩ := mem_filter.mp hx
    obtain ⟨hy',ey⟩ := mem_filter.mp hy
    exact g.inj i hi hx' hy' ((not_not.mp ex).trans (not_not.mp ey).symm)
  have sum := card_filter_add_card_filter_not (s:=G.pack i) (fun x => G.mate x ≠ a)
  have c : (G.pack i).card ≤ (P.erase a).card+2 := by
    change P.card + _ = _ at sum
    by_cases h : a ∈ P
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega
  have c' : ((G.pack i).card:ℝ) ≤ (P.erase a).card+2 := by exact_mod_cast c
  linarith [g.enough i hi]

/-- Worst completion of the first iteration. An earlier change
would be a fiber of a composition of higher-level labels. -/
structure Early (G : Ring) (U : Units G) where
  i : ℕ
  hi : i ∈ G.cores
  layers : List Labels
  label : ℕ
  Y : SetV
  hy : G.dst i Y
  gain : 0 < Leiden.General.delta G.w (G.core i) Y
    ((G.core i).filter (fun a => higher U.unit layers a = label))

structure Scale (G : Ring) : Prop where
  big : 200 ≤ G.b
  many : G.n*4/10^20 ≤ G.b
  count : (G.cores.card:ℝ) ≤ exp (G.n/10^24)

theorem rate (sc : Scale G) :
    G.cores.card * exp (-(9*G.b/40000)) ≤ exp (-(3*G.n/10^24)) := by
  apply (mul_le_mul_of_nonneg_right sc.count (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  linarith [sc.many, G.np]

end
end Leiden.CubicProcess
