module

public import Leiden.Split

@[expose] public section

/-! First-level obstruction, with a small allowance for mixed blocks.
a and b are the S and T masses of a block, respectively. Only blocks
containing S vertices are included in F. -/
namespace Leiden.Split
noncomputable section
open Finset Real
variable {ι : Type*}

def useful (F : Finset ι) (a b : ι → ℝ) (r : ℝ) :=
  F.filter fun i => 2*r*b i ≤ a i

def attraction (F : Finset ι) (a b : ι → ℝ) (r β : ℝ) :=
  ∑ i ∈ useful F a b r, exp (β*(a i-r*b i))

theorem retained_mass {F : Finset ι} {a b : ι → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ i ∈ F, 0 ≤ b i) :
    (∑ i ∈ F, a i) - 2*r*(∑ i ∈ F, b i) ≤ ∑ i ∈ useful F a b r, a i := by
  unfold useful
  rw [sum_filter,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  split
  · exact sub_le_self _ (by have := hb i hi; positivity)
  · linarith

theorem cold_floor {F : Finset ι} {a b : ι → ℝ} {r β : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ β) (ha : ∀ i ∈ F, 1 ≤ a i)
    (hb : ∀ i ∈ F, 0 ≤ b i)
    (hm : 2*r*(∑ i ∈ F, b i) < ∑ i ∈ F, a i) :
    exp (β/2) ≤ attraction F a b r β := by
  have hu : (useful F a b r).Nonempty := by
    by_contra hx
    have h := retained_mass hr hb (a:=a)
    rw [not_nonempty_iff_eq_empty.mp hx,sum_empty] at h
    linarith
  obtain ⟨i,hi⟩ := hu
  obtain ⟨hi₀,hi₁⟩ := mem_filter.mp hi
  unfold attraction
  apply le_trans _ (single_le_sum (f:=fun j => exp (β*(a j-r*b j)))
    (fun _ _ => (exp_pos _).le) hi)
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left
    (show 1/2 ≤ a i-r*b i by linarith [ha i hi₀]) ht]

theorem few_roots {F : Finset ι} {a b : ι → ℝ} {r β L : ℝ}
    (ht : 0 ≤ β) (ha : ∀ i ∈ F, 1 ≤ a i)
    (hz : attraction F a b r β < exp L) :
    (#(useful F a b r):ℝ) < exp L := by
  apply lt_of_le_of_lt _ hz
  unfold attraction
  rw [← mul_one (#(useful F a b r):ℝ), ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨h,h'⟩ := mem_filter.mp hi
  exact one_le_exp (mul_nonneg ht (by linarith [ha i h]))

/-- A singleton S visitor can only see a smaller target than at the
witness time. Compare its score with the final T score on that root. -/
theorem compare_weights {r β u x v : ℝ}
    (hr : 0 < r) (ht : 0 ≤ β)
    (hx : 2*r*x ≤ u) (hv : v ≤ u+x) :
    β*v ≤ (2+1/r)*(β*(u-r*x)) := by
  have hh : u+x ≤ (2+1/r)*(u-r*x) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hx hr.le]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hv.trans hh) ht

/-- Bound the total weight of all earlier targets that can grow
into useful blocks at a low-attraction witness time. -/
theorem light_roots {F R : Finset ι} {a b v : ι → ℝ} {r β L : ℝ}
    (hr : 0 < r) (ht : 0 ≤ β)
    (hz : attraction F a b r β < exp L)
    (hs : R ⊆ useful F a b r)
    (hv : ∀ i ∈ R, v i ≤ a i + b i) :
    (∑ i ∈ R, exp (β*v i)) ≤ exp ((2+1/r)*L) := by
  let f (i : ι) := exp (β*(a i-r*b i))
  have hu : (∑ i ∈ R, f i) ≤ exp L :=
    (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => (exp_pos _).le)).trans hz.le
  calc
    _ ≤ ∑ i ∈ R, exp ((1+1/r)*L) * f i := by
      apply sum_le_sum
      intro i hi
      have he := (single_le_sum (f:=f) (fun _ _ => (exp_pos _).le) hi).trans hu
      have ha : β*(a i-r*b i) ≤ L := exp_le_exp.mp he
      have hw := compare_weights hr ht (mem_filter.mp (hs hi)).2 (hv i hi)
      unfold f
      rw [← exp_add,exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+1/r by positivity)]
    _ ≤ exp ((1+1/r)*L) * exp L := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hu (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- At high attraction the T visitor must reject a large total weight. -/
theorem stay_bound {D Z L : ℝ} (hd : 1+Z ≤ D) (hz : exp L ≤ Z) :
    1/D ≤ exp (-L) := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) (by linarith)

/-- At low attraction the S visitor must hit a small collection of roots
while many independent vertices are available as singleton targets. -/
theorem hit_bound {D z t K : ℝ} (ht : 0 < t) (hd : t/2 ≤ D)
    (hz : z ≤ exp K) : z/D ≤ 2*exp K/t := by
  rw [div_le_div_iff₀ (by linarith) ht]
  nlinarith [mul_le_mul_of_nonneg_right hz ht.le,
    mul_le_mul_of_nonneg_left hd (exp_pos K).le]

end
end Leiden.Split
