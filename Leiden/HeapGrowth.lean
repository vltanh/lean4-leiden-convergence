module

public import Leiden.Dyadic

@[expose] public section
/-! The ordered portion of the first macro queue, and its priority
price. Only the initial two visitors can tie with an outside target.
After the first visit the passive sibling is already in the root. -/
namespace Leiden.HeapGrowth
open Finset Real
noncomputable section

/-- The first action in a root is the sibling choice from the dyadic
queue. Omit its passive partner's first visit if made before the
third unit. Every additional visit has a strict margin. -/
structure Arrival where
  unit : ℕ
  edges : ℝ
  penalty : ℝ
  outside : ℝ
  alternative : outside ≤ 1
  support : (2 ≤ edges ∧ penalty ≤ 1/2) ∨
    (2^104 ≤ edges ∧ penalty ≤ 6*(2:ℝ)^110/2^20)

def advance (a : Arrival) (F : Finset ℕ) : Option (Finset ℕ) :=
  if max 0 a.outside < a.edges - a.penalty then some (insert a.unit F) else none

def queue (F : Finset ℕ) : List Arrival → Option (Finset ℕ)
  | [] => some F
  | a :: q => (advance a F).bind (fun F' => queue F' q)

theorem grow (F : Finset ℕ) (q : List Arrival) :
    queue F q = some (F ∪ (q.map Arrival.unit).toFinset) := by
  induction q generalizing F with
  | nil => simp [queue]
  | cons a q ih =>
    have h : max 0 a.outside < a.edges-a.penalty := by
      have h1 := a.alternative
      rcases a.support with ⟨e,p⟩|⟨e,p⟩ <;> apply max_lt <;> linarith
    simp [queue, advance, h, ih, insert_union]

structure Phase where
  units : Finset ℕ
  seeds : Finset ℕ
  rest : List Arrival
  coverage : seeds ∪ (rest.map Arrival.unit).toFinset = units
  rank : ℕ → ℕ

def price (a : Phase) :=
  if queue a.seeds a.rest = some a.units then
    ∏ i ∈ a.units, (1/2:ℝ)^(a.rank i+1)
  else 0

/-- A dyadic priority interval of length 2^(-j-1) is assigned
at distance j from the last depth. -/
theorem priority {n : ℝ} (a : Phase)
    (budget : ∑ i ∈ a.units, ((a.rank i : ℝ)+1) ≤ n/10^29) :
    exp (-n/10^29) ≤ price a := by
  have h : exp (-1) ≤ 1/2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  unfold price
  rw [grow, a.coverage, ite_eq_left rfl]
  apply le_trans _ (prod_le_prod₀ (fun i _ => pow_nonneg (exp_pos _).le (a.rank i+1))
    (fun i _ => pow_le_pow_left₀ (exp_pos _).le h (a.rank i+1)) (s:=a.units))
  simp_rw [← exp_natCast_mul]
  rw [← exp_sum, ← sum_mul, exp_le_exp]
  push_cast
  linarith

structure Entry where
  scales : Finset ℕ
  level : ℕ → Leiden.Dyadic.Layer
  heap : Phase

def weight (a : Entry) (β : ℝ) :=
  (∏ j ∈ a.scales, Leiden.Dyadic.layerMass β (a.level j))*price a.heap

structure Size (a : Entry) (n : ℝ) : Prop where
  pairs : ∑ j ∈ a.scales, ((a.level j).pairs.card:ℝ) ≤ n
  tiers : ∑ i ∈ a.heap.units, ((a.heap.rank i : ℝ)+1) ≤ n/10^29

theorem entry {n β : ℝ} {a : Entry} (sizes : Size a n) (cold : 64 ≤ β) (hn : 0 < n) :
    exp (-n/10^26) ≤ weight a β := by
  have h := priority a.heap sizes.tiers
  apply le_trans _ (mul_le_mul (Leiden.Dyadic.path_price cold _ _ sizes.pairs) h
    (exp_pos _).le ((exp_pos _).le.trans (Leiden.Dyadic.path_price cold _ _ sizes.pairs)))
  rw [← exp_add, exp_le_exp]
  linarith

end
end Leiden.HeapGrowth
