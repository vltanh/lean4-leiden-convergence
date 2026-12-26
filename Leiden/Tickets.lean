module

public import Leiden.CubicProcess
public import Mathlib.Data.Fintype.Pi

@[expose] public section
/-! Expose a uniform rank in the padded ten-vertex ball and one
quarter of the sample interval. Count fibers before evaluating the
rest of the history. -/
namespace Leiden.Tickets
open Finset Real Leiden.CubicCuts Leiden.Mask
noncomputable section
abbrev Ticket := Fin 10 × Fin 4
abbrev Seed (U : SetV) := (i : ↥U) → Ticket
def win : Ticket := (0,0)
def marks {U : SetV} (f : Seed U) :=
  U.filter (fun i => ∃ h : i ∈ U, f ⟨i,h⟩ = win)

theorem contained {U : SetV} (f : Seed U) : marks f ⊆ U := filter_subset _ _

theorem selected {U : SetV} (f : Seed U) (i : ↥U) :
    i.val ∈ marks f ↔ f i = win := by
  simp [marks,i.property]

def choices (S : SetV) (i : ℕ) :=
  if i ∈ S then ({win} : Finset Ticket) else univ.erase win

theorem fiber {U S : SetV} (h : S ⊆ U) :
    univ.filter (fun f : Seed U => marks f = S) =
    Fintype.piFinset (fun i : ↥U => choices S i.val) := by
  ext f
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro e i
    rw [← e]
    simp only [choices, selected]
    split <;> simp_all
  · intro hf
    ext i
    by_cases hi : i ∈ U
    · have e := hf ⟨i,hi⟩
      rw [show i ∈ marks f ↔ f ⟨i,hi⟩ = win from selected f ⟨i,hi⟩]
      by_cases hs : i ∈ S <;> simp [choices,hs] at e ⊢ <;> exact e
    · exact iff_of_false (fun k => hi (contained f k)) (fun k => hi (h k))

theorem law {U S : SetV} (h : S ⊆ U) :
    (((univ.filter (fun f : Seed U => marks f = S)).card : ℝ) /
      Fintype.card (Seed U)) = mass U S := by
  rw [fiber h, Fintype.card_piFinset, show (univ : Finset ↥U) = U.attach by ext; simp, prod_attach U (fun i => (choices S i).card)]
  have e : Fintype.card (Seed U) = 40^U.card := by
    simp [Seed,Ticket]
  rw [e]
  push_cast
  have he : (∏ i ∈ U, ((choices S i).card:ℝ)) / 40^U.card =
      ∏ i ∈ U, ((choices S i).card:ℝ)/40 := by
    rw [prod_div_distrib,prod_const]
  rw [he]
  have k (i : ℕ) : ((choices S i).card:ℝ)/40 =
      if i ∈ S then (1/40:ℝ) else 39/40 := by
    by_cases hi : i ∈ S <;> norm_num [choices, hi,card_erase_of_mem, Ticket]
  simp_rw [k]
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr h,
    show U.filter (fun i => i ∉ S) = U \ S by ext; simp]
  rfl

theorem average (U : SetV) (z : SetV → ℝ) :
    (∑ f : Seed U, z (marks f)) / Fintype.card (Seed U) =
      ∑ S ∈ U.powerset, mass U S*z S := by
  have h (f : Seed U) (_ : f ∈ univ) : marks f ∈ U.powerset :=
    mem_powerset.mpr (contained f)
  rw [← sum_fiberwise_of_maps_to h (fun f => z (marks f)), div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro S hs
  have e : (∑ f : Seed U with marks f = S, z (marks f)) =
      ∑ _f : Seed U with marks _f = S, z S :=
    sum_congr rfl fun f hf => congrArg z (mem_filter.mp hf).2
  rw [e, sum_const,nsmul_eq_mul, ← law (mem_powerset.mp hs), div_eq_mul_inv]
  ring

end
end Leiden.Tickets
