module

public import Leiden.CubicLaw
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! Uniform random permutations with forbidden positions and pair
constraints. Only a lower bound on legal switches is needed. -/
namespace Leiden.SwitchingLaw
open Finset
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]

abbrev Perm (A : Type) := Equiv.Perm A

def swapAt (p : Perm A) (x y : A) : Perm A := (Equiv.swap x y).trans p

omit [Fintype A] in
theorem undo (p : Perm A) (x y : A) : swapAt (swapAt p x y) x y = p := by
  ext
  simp [swapAt]

/-- Switches may depend on the whole sampled permutation. -/
structure Rich (P : Finset (Perm A)) : Prop where
  nonempty : P.Nonempty
  many : ∀ p ∈ P, ∀ x, 9*Fintype.card A ≤ 10*(univ.filter (fun y => swapAt p x y ∈ P)).card

def hit (P : Finset (Perm A)) (S T : Finset A) :=
  P.filter (fun p => ∀ x ∈ S, p x ∈ T)

def choices (P : Finset (Perm A)) (p : Perm A) (x : A) :=
  univ.filter (fun y => swapAt p x y ∈ P)

def switchPair (S : Finset A) (x : A) (v : Perm A × A) : Perm A × A :=
  (if v.2 ∈ S then v.1 else swapAt v.1 x v.2, v.2)

omit [Fintype A] in
theorem switch_invol (S : Finset A) (x : A) : Function.Involutive (switchPair S x) := by
  rintro ⟨p,y⟩
  by_cases hy : y ∈ S <;> simp [switchPair,hy,undo]

theorem measure_card {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, if p i then (1:ℕ) else 0 := by simp

theorem switch_bound {P : Finset (Perm A)} (h : Rich P) (S T : Finset A) (x : A)
    (hx : x ∉ S) :
    (hit P (insert x S) T).card * (9*Fintype.card A) ≤ (hit P S T).card * (10*T.card) := by
  let L := ((hit P (insert x S) T) ×ˢ (univ : Finset A)).filter
    (fun v => swapAt v.1 x v.2 ∈ P)
  let R := ((hit P S T) ×ˢ (univ : Finset A)).filter (fun v => v.1 v.2 ∈ T)
  have bound : L.card ≤ R.card := by
    apply card_le_card_of_injOn (switchPair S x) _ (switch_invol S x).injective.injOn
    rintro ⟨p,y⟩ hv
    change (p,y) ∈ L at hv
    change switchPair S x (p,y) ∈ R
    simp only [L,hit,mem_filter,mem_product,mem_univ,and_true] at hv
    obtain ⟨⟨hp,good⟩,sw⟩ := hv
    have h0 (a) (ha : a ∈ S) := good a (mem_insert_of_mem ha)
    have hy0 := good x (mem_insert_self _ _)
    by_cases hy : y ∈ S
    · simp only [R,switchPair,hy,ite_true,mem_filter,mem_product,mem_univ,and_true,hit]
      exact ⟨⟨hp,h0⟩,h0 y hy⟩
    · simp only [R,switchPair,hy,ite_false,mem_filter,mem_product,mem_univ,and_true,hit]
      refine ⟨⟨sw,?_⟩,by simpa [swapAt] using hy0⟩
      intro a ha
      have ax : a ≠ x := by rintro rfl; contradiction
      have ay : a ≠ y := by rintro rfl; contradiction
      simpa [swapAt,Equiv.swap_apply_of_ne_of_ne ax ay] using h0 a ha
  have l : L.card = ∑ p ∈ hit P (insert x S) T, (choices P p x).card := by
    unfold L choices
    simp only [measure_card, sum_product]
  have r : R.card = (hit P S T).card*T.card := by
    have count (p : Perm A) :
        (∑ y : A, if p y ∈ T then 1 else 0 : ℕ) = T.card := by
      rw [Fintype.sum_equiv p _ (fun y => if y ∈ T then 1 else 0) (fun _ => rfl)]
      simp
    unfold R
    simp only [measure_card, sum_product]
    simp_rw [count,sum_const,smul_eq_mul]
  calc
    _ = ∑ _p ∈ hit P (insert x S) T, 9*Fintype.card A := by simp
    _ ≤ ∑ p ∈ hit P (insert x S) T, 10*(choices P p x).card :=
      sum_le_sum fun p hp => h.many p (mem_filter.mp hp).1 x
    _ = 10*L.card := by rw [l,mul_sum]
    _ ≤ 10*R.card := Nat.mul_le_mul_left _ bound
    _ = _ := by rw [r]; ring

variable {P : Finset (Perm A)}

theorem all_hits (h : Rich P) (S T : Finset A) {x : ℝ}
    (n : 0 < (Fintype.card A:ℝ)) (hx : 0 ≤ x) (size : (T.card:ℝ) = x*Fintype.card A) :
    ((hit P S T).card:ℝ) ≤ P.card * (10*x/9)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [hit]
  | @insert a S ha ih =>
    have b : ((hit P (insert a S) T).card:ℝ) * (9*Fintype.card A) ≤
        (hit P S T).card * (10*(T.card:ℝ)) := by exact_mod_cast switch_bound h S T a ha
    rw [size] at b
    rw [card_insert_of_notMem ha,pow_succ,← mul_assoc]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 9*Fintype.card A)
    apply b.trans
    apply (mul_le_mul_of_nonneg_right ih (by positivity : (0:ℝ) ≤ 10*(x*Fintype.card A))).trans
    exact le_of_eq (by ring)

def outgoing (p : Perm A) (T : Finset A) := (T.filter (fun a => p a ∉ T)).card

theorem moment_term (p : Perm A) (T : Finset A) (x : ℝ) :
    x^outgoing p T =
      ∑ S ∈ T.powerset, if ∀ a ∈ S, p a ∈ T then
        (1-x)^S.card * x^(T \ S).card else 0 := by
  let f := fun a => if p a ∈ T then 1-x else 0
  have e : x^outgoing p T = ∏ a ∈ T, (f a + x) := by
    unfold outgoing
    rw [← prod_const,prod_filter]
    apply prod_congr rfl
    intro a _
    by_cases h : p a ∈ T <;> simp [f,h]
  rw [e,prod_add f (fun _ => x)]
  apply sum_congr rfl
  intro S _
  split
  next h =>
    rw [prod_const]
    congr 1
    rw [← prod_const]
    apply prod_congr rfl
    intro a ha
    simp [f,h a ha]
  next h =>
    push Not at h
    obtain ⟨a,ha,he⟩ := h
    rw [prod_eq_zero ha (by simp [f,he] : f a = 0),zero_mul]

theorem moment (h : Rich P) (T : Finset A) {x : ℝ}
    (n : 0 < (Fintype.card A:ℝ)) (hx : 0 ≤ x) (one : x ≤ 1)
    (size : (T.card:ℝ) = x*Fintype.card A) :
    ∑ p ∈ P, x^outgoing p T ≤ P.card * ((1-x)*(10*x/9)+x)^T.card := by
  have hx' := sub_nonneg.mpr one
  simp_rw [moment_term]
  rw [sum_comm,← prod_const,prod_add (fun _ => (1-x)*(10*x/9)) (fun _ => x),mul_sum]
  apply sum_le_sum
  intro S _
  rw [← sum_filter,sum_const,nsmul_eq_mul,prod_const,prod_const,mul_pow]
  apply (mul_le_mul_of_nonneg_right (all_hits h S T n hx size)
    (by positivity : (0:ℝ) ≤ (1-x)^S.card*x^(T \ S).card)).trans
  exact le_of_eq (by ring)

end
end Leiden.SwitchingLaw
