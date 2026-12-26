module

public import Leiden.PortGeometry

@[expose] public section

/-! The finite cubic theorem on a common probability space. An
unobserved residual seed may supply all within-interval priorities,
tie-independent orders and higher-level decisions jointly. There
is no independence requirement across iterations for that seed. -/
namespace Leiden.CubicLaw
open Finset Real Leiden.General Leiden.CubicCuts Leiden.CubicProcess
  Leiden.PortGeometry Leiden.HeapGrowth Leiden.Singleton Leiden.Layout
noncomputable section

/-- A finite convex mixture. The horizon may be chosen before this
seed; each seed supplies its own complete adaptive response tree. -/
structure Noise where
  ids : SetV
  w : ℕ → ℝ
  pos : ∀ i ∈ ids, 0 ≤ w i
  normalized : ∑ i ∈ ids, w i = 1

/-- On a successful entry draw we count only until the first change.
Histories outside this event and all waiting after the first change
are discarded. -/
def partialMean {G : Ring} (a : Entry) (β : ℝ) (U : Units G) (noise : Noise)
    (T : ℕ) (play : ℕ → ∀ t, Early G U ⊕ Continuation G t) :=
  ∑ t ∈ range T, ∑ i ∈ noise.ids, noise.w i * retained a β (play i t)

theorem finite_cubic {G : Ring} {N : ℝ} (geometryData : Ports G N)
    {a : Entry} (layout : Order G a) {β : ℝ} (cold : 64 ≤ β) (U : Units G) :
    (∃ i ∈ G.cores, ∃ X ⊆ G.core i, 0 < delta G.w (G.core i) ∅ X) ∧
    (∀ i ∈ G.cores, ∀ x ∈ G.core i, ∀ Y, G.dst i Y →
      delta G.w (G.core i) Y {x} ≤ 0) ∧
    ∃ T : ℕ, ∀ (noise : Noise) (play : ℕ → ∀ t, Early G U ⊕ Continuation G t),
      exp (G.n/10^24) ≤ partialMean a β U noise T play := by
  obtain ⟨miss,localOK,T,ht⟩ :=
    cubic_singleton (geometry geometryData) (scale geometryData) (size layout) cold U
  refine ⟨miss,localOK,T,?_⟩
  intro noise play
  unfold partialMean
  rw [sum_comm]
  calc
    _ = ∑ i ∈ noise.ids, noise.w i * exp (G.n/10^24) := by
      rw [← sum_mul,noise.normalized,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ht (play i)).le (noise.pos i hi)

end
end Leiden.CubicLaw
