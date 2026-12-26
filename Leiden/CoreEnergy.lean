module

public import Leiden.Landscape

@[expose] public section

/-! Compute the cut deficit against two reference communities from
finite vertex sets, without assuming a cut accounting identity. -/
namespace Leiden.CoreEnergy
open Finset Leiden.General Leiden.Modularity
noncomputable section
variable {V I : Type*} [DecidableEq V] [DecidableEq I]
def part (A : Finset V) (p : V → I) (i : I) := A.filter (fun v => p v = i)

variable (w : V → V → ℝ) (A B : Finset V) (p : V → I) (S : Finset I)

def energy (A : Finset V) := interaction w A A/2

def cut (A : Finset V) (i : I) :=
  interaction w (part A p i) (A \ part A p i)

theorem deficit (cover : ∀ v ∈ A, p v ∈ S) :
    energy w A = (∑ i ∈ S, energy w (part A p i)) + (∑ i ∈ S, cut w p A i)/2 := by
  have h (i : I) : interaction w (part A p i) A =
      interaction w (part A p i) (part A p i) + cut w p A i := by
    have hi : part A p i ⊆ A := filter_subset _ _
    unfold cut
    rw [← union_right w (show Disjoint (part A p i) (A \ part A p i) from disjoint_sdiff),
      union_sdiff_of_subset hi]
  have hs : ∑ i ∈ S, interaction w (part A p i) A = interaction w A A :=
    sum_fiberwise_of_maps_to cover (fun x => ∑ y ∈ A, w x y)
  simp_rw [h] at hs
  rw [sum_add_distrib] at hs
  unfold energy
  rw [← hs, add_div]
  simp_rw [div_eq_mul_inv, ← sum_mul]

theorem merge (sym : ∀ i j, w i j = w j i) (hd : Disjoint A B) :
    energy w (A ∪ B) = energy w A + energy w B + interaction w A B := by
  unfold energy
  rw [union_left w hd, union_right w hd, union_right w hd,
      symmetric w sym B A]
  ring

theorem two_cores (adj : V → V → ℝ) (d : V → ℝ) (M : ℝ)
    (sym : ∀ i j, adj i j = adj j i) (hd : Disjoint A B)
    (cover : ∀ v ∈ A ∪ B, p v ∈ S) :
    let r := reward adj d M
    energy r A + energy r B - (∑ i ∈ S, energy r (part (A ∪ B) p i)) =
      ((∑ i ∈ S, cut r p A i) + ∑ i ∈ S, cut r p B i)/2 +
      (∑ i ∈ S, (∑ x ∈ part A p i, d x)*(∑ x ∈ part B p i, d x)/M) -
      ∑ i ∈ S, interaction adj (part A p i) (part B p i) := by
  let r := reward adj d M
  have hw (i j : V) : r i j = r j i := by
    unfold r reward
    rw [sym i j, mul_comm]
  have step (i : I) : energy r (part (A ∪ B) p i) =
      energy r (part A p i) + energy r (part B p i) +
      (interaction adj (part A p i) (part B p i) -
        (∑ x ∈ part A p i, d x)*(∑ x ∈ part B p i, d x)/M) := by
    have h : Disjoint (part A p i) (part B p i) :=
      hd.mono (filter_subset _ _) (filter_subset _ _)
    have e : part (A ∪ B) p i = part A p i ∪ part B p i := filter_union _ _ _
    rw [e, merge r _ _ hw h, ← pair_sum]
  dsimp only
  unfold r at step
  rw [deficit r A p S (fun v hv => cover v (mem_union_left _ hv)),
      deficit r B p S (fun v hv => cover v (mem_union_right _ hv))]
  simp_rw [step, sum_add_distrib, sum_sub_distrib]
  ring

end
end Leiden.CoreEnergy
