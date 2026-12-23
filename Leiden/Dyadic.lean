import Leiden.CubicCuts

/-! Local moving projected to a dyadic matching. The current singleton
nodes are indexed by pair and side. With the other pairs either free
or formed, their offers are bounded by the singleton offer. -/
namespace Leiden.Dyadic
open Real Finset
noncomputable section

def offer (penalty edges size : ℝ) := edges - size*penalty

inductive Choice where
  | stay | sibling | other

/-- The best nonsibling includes the empty target. The sibling has
first priority in a tie. Once paired, its offer is the incumbent. -/
def best (paired : Bool) (penalty edges size : ℝ) : Choice :=
  let b := max 0 (offer penalty edges size)
  let a := 1-penalty
  if paired then (if a < b then .other else .stay)
  else if 0 < a ∧ b ≤ a then .sibling else .other

theorem choose {p e s : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1/2)
    (edge : e ≤ 1) (sz : 1 ≤ s) (paired : Bool) :
    best paired p e s = if paired then .stay else .sibling := by
  have h : max 0 (offer p e s) ≤ 1-p :=
    max_le (by linarith) (by unfold offer; nlinarith)
  cases paired <;> simp [best, h, not_lt.mpr h, show 0 < 1-p by linarith]

structure Offer where
  pair : ℕ
  edges : ℝ
  size : ℝ
  one : edges ≤ 1
  pos : 1 ≤ size

/-- An outside choice would abort the projected queue. -/
def move (p : ℝ) (a : Offer) (F : Finset ℕ) : Option (Finset ℕ) :=
  match best (decide (a.pair ∈ F)) p a.edges a.size with
  | .stay => some F
  | .sibling => some (insert a.pair F)
  | .other => none

def queue (p : ℝ) (F : Finset ℕ) : List Offer → Option (Finset ℕ)
  | [] => some F
  | a::t => (move p a F).bind (fun F' => queue p F' t)

theorem complete {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1/2) (q : List Offer)
    (F : Finset ℕ) : queue p F q = some (F ∪ (q.map Offer.pair).toFinset) := by
  induction q generalizing F with
  | nil => simp [queue]
  | cons a q ih =>
    have e : move p a F = some (insert a.pair F) := by
      unfold move
      rw [choose lo hi a.one a.pos]
      by_cases h : a.pair ∈ F <;> simp [h]
    simp [queue,e,ih,insert_union]

def cost (p β : ℝ) := 1 - (1/(1+exp (β*(1-p))))^2

theorem two_visits {p β : ℝ} (hi : p ≤ 1/2) (cold : 64 ≤ β) :
    exp (-(2/10^27)) ≤ cost p β := by
  have h1 : (10:ℝ)^27 ≤ exp 64 := by
    have h : (33/32:ℝ) ≤ exp (1/32) := by linarith [add_one_le_exp (1/32)]
    have h' := pow_le_pow_left₀ (by norm_num) h 32
    rw [← exp_nat_mul] at h'
    norm_num at h'
    have hp : (267/100:ℝ) ≤ exp 1 := by linarith
    have h64 := pow_le_pow_left₀ (by norm_num) hp 64
    rw [← exp_nat_mul] at h64
    norm_num at h64
    linarith
  have h2 : (10:ℝ)^27 ≤ (1+exp (β*(1-p)))^2 := by
    apply h1.trans
    apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le
      (show exp (β*(1-p)) ≤ 1+exp (β*(1-p)) by linarith) 2)
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    nlinarith
  have h3 : (1/(1+exp (β*(1-p))))^2 ≤ 1/(10:ℝ)^27 := by
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have h4 : exp (-(2/10^27)) ≤ 1-1/(10:ℝ)^27 := by
    rw [exp_neg, ← one_div]
    apply le_trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2/10^27+1)
      (add_one_le_exp _))
    norm_num
  exact h4.trans (sub_le_sub_left h3 _)

structure Layer where
  pairs : Finset ℕ
  visits : List Offer
  cover : (visits.map Offer.pair).toFinset = pairs
  penalty : ℝ
  lo : 0 ≤ penalty
  hi : penalty ≤ 1/2

def layerMass (β : ℝ) (a : Layer) : ℝ :=
  if queue a.penalty ∅ a.visits = some a.pairs then
    cost a.penalty β ^ a.pairs.card else 0

theorem layer_price {β : ℝ} (cold : 64 ≤ β) (a : Layer) :
    exp (-(a.pairs.card:ℝ)*(2/10^27)) ≤ layerMass β a := by
  unfold layerMass
  rw [complete a.lo a.hi, a.cover, empty_union, if_pos rfl, neg_mul, ← mul_neg,
      exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (two_visits a.hi cold) _

theorem path_price {β n : ℝ} (cold : 64 ≤ β) (q : Finset ℕ) (l : ℕ → Layer)
    (budget : ∑ j ∈ q, ((l j).pairs.card:ℝ) ≤ n) :
    exp (-n*(2/10^27)) ≤ ∏ j ∈ q, layerMass β (l j) := by
  apply le_trans _ (prod_le_prod (fun _ _ => (exp_pos _).le)
    (fun j _ => layer_price cold (l j)) (s:=q))
  rw [← exp_sum, ← sum_mul, sum_neg_distrib, exp_le_exp]
  linarith
end
end Leiden.Dyadic
