module

public import Mathlib.Data.Nat.Choose.Central
public import Leiden.Graph

@[expose] public section

/-!
A shadow history runs all refinements without executing any positive move.
The law may be any finite mixture of nested histories. Vertices are labelled
uniformly after the history is sampled. The result also covers a random
finite history with no deterministic bound on its depth, by grouping
outcomes that yield the same family of distinct blocks.
-/
namespace Leiden
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V]

def Nested (C : Finset V) (H : Finset (Finset V)) : Prop :=
  (∀ B ∈ H, B ⊆ C) ∧
  ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- A newly constructed union cannot cross any previously recorded block. -/
theorem add_block {C B : Finset V} {H : Finset (Finset V)}
    (hn : Nested C H) (hb : B ⊆ C)
    (step : ∀ A ∈ H, A ⊆ B ∨ Disjoint A B) :
    Nested C (insert B H) := by
  constructor
  · intro A ha
    rcases mem_insert.mp ha with rfl|ha
    · exact hb
    · exact hn.1 _ ha
  · intro A ha0 D hd0
    rcases mem_insert.mp ha0 with hh|ha <;> rcases mem_insert.mp hd0 with hh2|hd
    · rw [hh,hh2]
      exact Or.inl (Subset.refl _)
    · rw [hh]
      rcases step _ hd with h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h.symm)
    · rw [hh2]
      rcases step _ ha with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · exact hn.2 _ ha _ hd

def levelSize (H : Finset (Finset V)) (j : ℕ) :=
  H.filter (fun B => #B = j)

theorem packing {C : Finset V} {H : Finset (Finset V)}
    (hn : Nested C H) (j : ℕ) : #(levelSize H j) * j ≤ #C := by
  let F := levelSize H j
  have hf (A : Finset V) (ha : A ∈ F) : A ∈ H ∧ #A = j := mem_filter.mp ha
  have hd : (↑F : Set (Finset V)).PairwiseDisjoint id := by
    intro A ha B hb ne
    obtain ⟨ha',ea⟩ := hf A ha
    obtain ⟨hb',eb⟩ := hf B hb
    rcases hn.2 A ha' B hb' with hs|hs|hs
    · exact (ne (eq_of_subset_of_card_le hs (by omega))).elim
    · exact (ne (eq_of_superset_of_card_ge hs (by omega))).elim
    · exact hs
  have he : F.biUnion id ⊆ C :=
    biUnion_subset_iff_forall_subset.mpr fun A ha => hn.1 A (hf A ha).1
  calc
    #F * j = ∑ _A ∈ F, j := by simp
    _ = ∑ A ∈ F, #(id A) := sum_congr rfl fun A ha => (hf A ha).2.symm
    _ = #(F.biUnion id) := (card_biUnion hd).symm
    _ ≤ _ := card_le_card he

def exposed (r : ℝ) (k h : ℕ) (S : Finset V) (H : Finset (Finset V)) : Prop :=
  ∃ B ∈ H, wins r k h S B

theorem exposed_iff {C S : Finset V} {H : Finset (Finset V)} {r : ℝ} {k : ℕ}
    (hr : 1 ≤ r) (hk : 0 < k) (hc : #C = 2*k)
    (hn : Nested C H) (hs : S ∈ C.powersetCard k) :
    exposed r k 1 S H ↔ S ∈ H := by
  constructor
  · rintro ⟨B,hb,hw⟩
    rwa [← (wins_iff hr hk hc hs (hn.1 B hb)).mp hw]
  · intro hb
    exact ⟨S,hb,(wins_iff hr hk hc hs (hn.1 S hb)).mpr rfl⟩

/- Number of possible planted sets that even allow escape, per history. -/
open Classical in
def hits (C : Finset V) (r : ℝ) (k h : ℕ) (H : Finset (Finset V)) :=
  (C.powersetCard k).filter (fun S => exposed r k h S H)

theorem hit_cap {C : Finset V} {H : Finset (Finset V)} {r : ℝ} {k : ℕ}
    (hr : 1 ≤ r) (hk : 0 < k) (hc : #C = 2*k) (hn : Nested C H) :
    #(hits C r k 1 H) ≤ 2 := by
  classical
  have he : hits C r k 1 H ⊆ levelSize H k := by
    intro S hs
    obtain ⟨hs', hw⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨(exposed_iff hr hk hc hn hs').mp hw,
      (mem_powersetCard.mp hs').2⟩
  exact (card_le_card he).trans (Nat.le_of_mul_le_mul_right
    ((packing hn k).trans hc.le) hk)

/-- Finite law of unlabelled histories. The inner denominator counts
all equiprobable choices of the k vertices bearing label S. -/
def hazard {Ω : Type*} (Ω₀ : Finset Ω) (p : Ω → ℝ) (C : Finset V)
    (r : ℝ) (k h : ℕ) (trace : Ω → Finset (Finset V)) : ℝ :=
  ∑ w ∈ Ω₀, p w * (#(hits C r k h (trace w)) / (#(C.powersetCard k) : ℝ))

theorem hazard_cap {Ω : Type*} {Ω₀ : Finset Ω} {p : Ω → ℝ} {C : Finset V}
    {trace : Ω → Finset (Finset V)} {r : ℝ} {k h b : ℕ}
    (hc : #C = 2*k) (hp : ∀ w ∈ Ω₀, 0 ≤ p w) (ht : ∑ w ∈ Ω₀, p w = 1)
    (cap : ∀ w ∈ Ω₀, #(hits C r k h (trace w)) ≤ b) :
    hazard Ω₀ p C r k h trace ≤ (b : ℝ) / (2*k).choose k := by
  unfold hazard
  rw [card_powersetCard,hc]
  calc
    _ ≤ ∑ w ∈ Ω₀, p w * ((b : ℝ) / (2*k).choose k) := by
      apply sum_le_sum
      intro w hw
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (cap w hw)) (by positivity)) (hp w hw)
    _ = _ := by rw [← sum_mul,ht,one_mul]

theorem escape_bound {Ω : Type*} {Ω₀ : Finset Ω} {p : Ω → ℝ} {C : Finset V}
    {trace : Ω → Finset (Finset V)} {r : ℝ} {k : ℕ}
    (hr : 1 ≤ r) (hk : 0 < k) (hc : #C = 2*k) (hp : ∀ w ∈ Ω₀, 0 ≤ p w)
    (ht : ∑ w ∈ Ω₀, p w = 1) (hn : ∀ w ∈ Ω₀, Nested C (trace w)) :
    hazard Ω₀ p C r k 1 trace ≤ 2 / ((2*k).choose k : ℝ) := by
  have h := hazard_cap hc hp ht (fun w hw => hit_cap hr hk hc (hn w hw))
  norm_num at h
  exact h

theorem geometric_scale (k : ℕ) :
    (4:ℝ)^k ≤ (2*(k:ℝ)+1) * ((2*k).choose k : ℝ) := by
  exact_mod_cast (show 4^k ≤ (2*k+1) * (2*k).choose k from
    Nat.four_pow_le_two_mul_add_one_mul_centralBinom k)

end
end Leiden
