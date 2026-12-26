module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! General graphs. A symmetric pair score can be positive, zero or
negative. Blocks and improving subsets are actual finite vertex sets. -/
namespace Leiden.General
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V] (w : V → V → ℝ)

def interaction (A B : Finset V) := ∑ x ∈ A, ∑ y ∈ B, w x y
def delta (A B X : Finset V) := interaction w X B - interaction w X (A \ X)

omit [DecidableEq V] in
lemma symmetric (hw : ∀ x y, w x y = w y x) (A B : Finset V) :
    interaction w A B = interaction w B A := by
  unfold interaction
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => hw x y

lemma union_left {X Y : Finset V} (hd : Disjoint X Y) (Z : Finset V) :
    interaction w (X ∪ Y) Z = interaction w X Z + interaction w Y Z := by
  unfold interaction
  rw [sum_union hd]

lemma union_right {X Y : Finset V} (hd : Disjoint X Y) (Z : Finset V) :
    interaction w Z (X ∪ Y) = interaction w Z X + interaction w Z Y := by
  unfold interaction
  simp_rw [sum_union hd,sum_add_distrib]

lemma pieces {A X Y : Finset V} (hx : X ⊆ A) (hy : Y ⊆ X) :
    A \ Y = (X \ Y) ∪ (A \ X) := by
  ext v
  simp only [mem_sdiff,mem_union]
  by_cases h : v ∈ X
  · simp [h,hx h]
  · have hn : v ∉ Y := fun hv => h (hy hv)
    simp [h,hn]

lemma split_identity (hw : ∀ x y, w x y = w y x) {A B X Y : Finset V}
    (hx : X ⊆ A) (hy : Y ⊆ X) :
    delta w A B Y + delta w A B (X \ Y) =
      delta w A B X - 2*interaction w (X \ Y) Y := by
  have hz : X \ Y ⊆ X := sdiff_subset
  have hd : Disjoint (X \ Y) (A \ X) :=
    disjoint_sdiff.mono_left hz
  have he : Disjoint Y (A \ X) := disjoint_sdiff.mono_left hy
  have hadd (D : Finset V) :
      interaction w X D = interaction w Y D + interaction w (X \ Y) D := by
    simpa [union_sdiff_of_subset hy] using
      (union_left w (show Disjoint Y (X \ Y) from disjoint_sdiff) D)
  unfold delta
  rw [pieces hx hy,pieces hx hz,Finset.sdiff_sdiff_eq_self hy,
    union_right w hd,union_right w he,hadd B,hadd (A \ X),
    symmetric w hw Y (X \ Y)]
  ring

/-- Reachable seed block. Appending a vertex requires both target
eligibility in A and strict positive score against the target. -/
inductive Grows (A : Finset V) : Finset V → Prop where
  | seed (v : V) (hv : v ∈ A) : Grows A {v}
  | join {Y : Finset V} {v : V} (prev : Grows A Y)
      (hv : v ∈ A) (fresh : v ∉ Y)
      (eligible : 0 ≤ interaction w Y (A \ Y))
      (score : 0 < ∑ y ∈ Y, w v y) : Grows A (insert v Y)

lemma nonempty {A X : Finset V} (hg : Grows w A X) : X.Nonempty := by
  cases hg <;> simp

def Better (A B X : Finset V) : Prop :=
  0 < delta w A B X ∨ 0 < delta w A ∅ X

/-- A minimal improving set can grow from every seed. Each proper
nonempty prefix admits a next vertex with a quantitative gain. -/
theorem quantitative_witness (hw : ∀ x y, w x y = w y x) {A B Z : Finset V}
    (hz : Z ⊆ A) (hg : 0 < delta w A B Z) :
    ∃ X ⊆ Z, X.Nonempty ∧ ∃ D, (D = B ∨ D = ∅) ∧ 0 < delta w A D X ∧
      ∀ Y ⊂ X, Y.Nonempty →
        0 ≤ interaction w Y (A \ Y) ∧
        delta w A D X ≤ 2 * interaction w (X \ Y) Y ∧
        ∃ u ∈ X \ Y, delta w A D X ≤
          2 * ((X \ Y).card : ℝ) * ∑ y ∈ Y, w u y := by
  classical
  let candidates := Z.powerset.filter (Better w A B)
  have hne : candidates.Nonempty :=
    ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),Or.inl hg⟩⟩
  obtain ⟨X,hX,hmin⟩ := exists_min_image candidates card hne
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hX
  have hXZ := mem_powerset.mp h₁
  have hXA := hXZ.trans hz
  have hsmall (Y : Finset V) (hy : Y ⊂ X) :
      delta w A B Y ≤ 0 ∧ delta w A ∅ Y ≤ 0 := by
    have hn : ¬ Better w A B Y := by
      intro he
      have hc : Y ∈ candidates := mem_filter.mpr
        ⟨mem_powerset.mpr (hy.1.trans hXZ),he⟩
      exact (not_lt.mpr (hmin _ hc)) (card_lt_card hy)
    exact ⟨le_of_not_gt (fun h => hn (Or.inl h)),le_of_not_gt (fun h => hn (Or.inr h))⟩
  have hxne : X.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at h₂
    simp [Better,delta,interaction] at h₂
  obtain ⟨D,hd,pos⟩ : ∃ D, (D = B ∨ D = ∅) ∧ 0 < delta w A D X := by
    rcases h₂ with h | h
    · exact ⟨B, Or.inl rfl, h⟩
    · exact ⟨∅, Or.inr rfl, h⟩
  refine ⟨X, hXZ, hxne, D, hd, pos, ?_⟩
  intro Y hy nonemptyY
  have hz' : X \ Y ⊂ X := by
    obtain ⟨z,hz⟩ := nonemptyY
    exact (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨z,hy.1 hz,fun h => (mem_sdiff.mp h).2 hz⟩
  have small (T : Finset V) (hT : T ⊂ X) : delta w A D T ≤ 0 := by
    rcases hd with rfl | rfl
    · exact (hsmall T hT).1
    · exact (hsmall T hT).2
  have cut : delta w A D X ≤ 2 * interaction w (X \ Y) Y := by
    linarith [small Y hy, small _ hz', split_identity w hw (B := D) hXA hy.1]
  refine ⟨by simpa [delta, interaction] using (hsmall Y hy).2, cut, ?_⟩
  obtain ⟨u,hu,hmax⟩ := exists_max_image (X \ Y) (fun v => ∑ y ∈ Y, w v y)
    (sdiff_nonempty.mpr hy.2)
  refine ⟨u,hu,cut.trans ?_⟩
  rw [mul_assoc]
  have hsum := sum_le_sum hmax
  rw [sum_const, nsmul_eq_mul] at hsum
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)

/-- Minimality may be taken over just the specified destination and
the empty destination. The set need not be minimal for other moves. -/
theorem witness (hw : ∀ x y, w x y = w y x) {A B Z : Finset V}
    (hz : Z ⊆ A) (hg : 0 < delta w A B Z) :
    ∃ X ⊆ Z, Better w A B X ∧ Grows w A X := by
  classical
  obtain ⟨X,hXZ,hxne,D,hd,pos,extend⟩ := quantitative_witness w hw hz hg
  have hXA := hXZ.trans hz
  have h₂ : Better w A B X := by
    rcases hd with rfl | rfl
    · exact Or.inl pos
    · exact Or.inr pos
  obtain ⟨v,hv⟩ := hxne
  let R := X.powerset.filter (Grows w A)
  have hR : R.Nonempty := ⟨{v}, mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr hv),Grows.seed v (hXA hv)⟩⟩
  obtain ⟨Y,hY,hmax⟩ := exists_max_image R card hR
  obtain ⟨hsub,hgr⟩ := mem_filter.mp hY
  have hy := mem_powerset.mp hsub
  refine ⟨X,hXZ,h₂,?_⟩
  by_cases eq : X ⊆ Y
  · rwa [Subset.antisymm eq hy]
  have hy' : Y ⊂ X := ssubset_def.mpr ⟨hy,eq⟩
  obtain ⟨elig,_,u,hu,hscore⟩ := extend Y hy' (nonempty w hgr)
  have hg' : 0 < ∑ y ∈ Y, w u y := by
    by_contra! hn
    exact (pos.trans_le hscore).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)
  obtain ⟨hu₁,hu₂⟩ := mem_sdiff.mp hu
  have hr : insert u Y ∈ R := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hu₁ hy),Grows.join hgr (hXA hu₁) hu₂ elig hg'⟩
  have h := hmax _ hr
  rw [card_insert_of_notMem hu₂] at h
  omega

omit [DecidableEq V] in
/-- Summing node stability inside one community. -/
theorem local_density (A : Finset V) (γ : ℝ) (degree : V → ℝ)
    (stable : ∀ v ∈ A, γ*((#A:ℝ)-1) ≤ degree v) :
    γ*(#A:ℝ)*((#A:ℝ)-1) ≤ ∑ v ∈ A, degree v := by
  have h := sum_le_sum stable
  rw [sum_const,nsmul_eq_mul] at h
  linarith

/-- Exact upper root of the quadratic constraint imposed by cycle rank. -/
theorem cycle_root {γ b k : ℝ} (hg : 0 < γ)
    (hd : γ*k*(k-1) ≤ 2*(b+k-1)) :
    k ≤ (γ+2+Real.sqrt ((2-γ)^2+8*γ*b))/(2*γ) := by
  have e : (2*γ*k-(γ+2))^2 ≤ (2-γ)^2+8*γ*b := by
    nlinarith only [mul_le_mul_of_nonneg_left hd hg.le]
  have h := Real.le_sqrt_of_sq_le e
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- A connected ambient graph with excess b has at most b+k-1 edges
inside any k-vertex nonempty set. A constant or square-root size bound
follows according to which term in the edge budget dominates. -/
theorem excess_cap {γ b k : ℝ} (hg : 0 < γ) (hk : 1 ≤ k) (hb : 0 ≤ b)
    (hd : γ*k*(k-1) ≤ 2*(b+k-1)) :
    k ≤ max (4/γ) (1+Real.sqrt (4*b/γ)) := by
  by_cases h : k ≤ 4/γ
  · exact le_max_of_le_left h
  have h₁ : 4 < k*γ := (div_lt_iff₀ hg).mp (lt_of_not_ge h)
  have h₂ : (k-1)^2 ≤ 4*b/γ := by
    rw [le_div_iff₀ hg]
    nlinarith [mul_nonneg (show 0 ≤ k*γ-4 by linarith) (show 0 ≤ k-1 by linarith),
      mul_nonneg hg.le (show 0 ≤ k-1 by linarith)]
  have h₃ := (Real.le_sqrt (by linarith : 0 ≤ k-1) (by positivity)).mpr h₂
  exact le_max_of_le_right (by linarith)

end
end Leiden.General
