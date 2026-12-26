module

public import Leiden.Modularity

@[expose] public section

/-! Modularity on graphs covered by a pair of hubs. The imbalance
process records shared attachments, with exceptional steps for
attachments initiated by a hub. -/
namespace Leiden.Modularity.Cover
open Finset Real Leiden.General

/-- Nonpositive pair scores within a moving set bound its gain by the
sum of the corresponding individual gains. -/
theorem nonhub_group {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (sym : ∀ x y, w x y = w y x) {A B X : Finset V} (sub : X ⊆ A)
    (indep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → w x y ≤ 0) :
    delta w A B X ≤ ∑ x ∈ X, delta w A B {x} := by
  induction X using Finset.induction_on with
  | empty => simp [delta, interaction]
  | @insert x X hx ih =>
    have inc : X ⊆ insert x X := subset_insert _ _
    have smaller := ih (inc.trans sub)
      (fun u hu v hv => indep u (inc hu) v (inc hv))
    have cut : interaction w X {x} ≤ 0 := by
      simp only [interaction, sum_singleton]
      exact sum_nonpos fun y hy =>
        indep y (inc hy) x (mem_insert_self _ _) (by rintro rfl; contradiction)
    have eq := split_identity w sym (B := B) sub (singleton_subset_iff.mpr (mem_insert_self x X))
    rw [sdiff_singleton_eq_erase, erase_insert hx] at eq
    rw [sum_insert hx]
    linarith

/-- On a shore consisting entirely of nonhubs the cut equals its volume. -/
theorem nonhub_split {m : ℝ} (hm : 0 < m) (u : ℝ) :
    u * (2*m-u) / (2*m) - u ≤ 0 := by
  rw [sub_nonpos, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg u]

/-- A change of one in shore volume costs strictly less than one edge. -/
theorem private_cost {m u : ℝ} (hm : 0 < m) (lo : 0 ≤ u) (hi : u+1 ≤ 2*m) :
    |(u+1)*(2*m-u-1)/(2*m) - u*(2*m-u)/(2*m)| ≤ 1-1/(2*m) := by
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2*m),
    div_le_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), abs_le]
  constructor <;> linarith

/-- The split with all private leaves attached has volumes m ± u. -/
theorem split_criterion {s t e m : ℝ} (hm : 0 < m) (size : m = s+2*t+e) (u : ℝ) :
    t+e < (m+u)*(m-u)/(2*m) ↔ u^2 < m*(s-e) := by
  rw [lt_div_iff₀ (by positivity), size]
  constructor <;> intro h <;> linarith

/-- Interaction of the hub blocks with f private and h shared attachments. -/
theorem merger_identity {a b s t e m f h : ℝ} (hm : 0 < m)
    (size : m = s+2*t+e) (vol : a+b = m+e+f+2*h) :
    e+h-a*b/(2*m) = (e-f)/2 + ((a-b)^2-(s-f+2*(t-h))^2)/(8*m) := by
  have r : s-f+2*(t-h) = 2*m-(a+b) := by linarith
  rw [r]
  field_simp
  linarith [congrArg (fun z : ℝ => m*z) vol]

theorem merger_upper {a b s t e m f h d : ℝ} (hm : 0 < m)
    (size : m = s+2*t+e) (vol : a+b = m+e+f+2*h)
    (hf : f ≤ s) (hh : h ≤ t) (width : |a-b| ≤ s+f+d) :
    e+h-a*b/(2*m) ≤ e/2 + (-4*f*(m-s)+2*(s+f)*d+d^2)/(8*m) := by
  have upper : (a-b)^2 ≤ (s+f+d)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) width 2
  have lower : (s-f)^2 ≤ (s-f+2*(t-h))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [merger_identity hm size vol]
  field_simp
  linarith

/-- The band of width √t keeps the price of a hub decision bounded. -/
theorem large_merger {a b s t e m f h : ℝ} (hm : 0 < m)
    (size : m = s+2*t+e) (vol : a+b = m+e+f+2*h)
    (he : 0 ≤ e) (edge : e ≤ 1) (hs : 0 ≤ s) (ht : 16 ≤ t)
    (lo : s/8 ≤ f) (hi : f ≤ s) (hh : h ≤ t) (width : |a-b| ≤ s+f+√t) :
    e+h-a*b/(2*m) ≤ 1 := by
  apply (merger_upper hm size vol hi hh width).trans
  have sq := Real.sq_sqrt (by linarith : 0 ≤ t)
  have rt := Real.sqrt_nonneg t
  have big : 4 ≤ √t := by nlinarith
  have margin : 4*√t ≤ t := by nlinarith
  have loss : s*t ≤ 4*f*(m-s) := by
    nlinarith [mul_le_mul_of_nonneg_right lo (by linarith : 0 ≤ m-s),
      mul_nonneg hs he]
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left margin hs, mul_le_mul_of_nonneg_right hi rt,
    mul_le_mul_of_nonneg_right edge hm.le]

/-- Bounded t gives a bound even before the private attachments. -/
theorem small_merger {a b s t e m f h : ℝ} (hm : 0 < m)
    (size : m = s+2*t+e) (vol : a+b = m+e+f+2*h)
    (he : 0 ≤ e) (edge : e ≤ 1) (ht : 0 ≤ t)
    (lo : 0 ≤ f) (hi : f ≤ s) (hh : h ≤ t) (width : |a-b| ≤ s+f+2*t) :
    e+h-a*b/(2*m) ≤ 1+t := by
  apply (merger_upper hm size vol hi hh width).trans
  have loss := mul_nonneg lo (by linarith : 0 ≤ m-s)
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  nlinarith only [loss, mul_le_mul_of_nonneg_right edge hm.le, hm,
    mul_le_mul_of_nonneg_right hi ht, mul_le_mul_of_nonneg_right size.le ht,
    mul_le_mul_of_nonneg_right size.ge ht, mul_nonneg he ht, sq_nonneg t]

/-- After the last crossing, increments are dominated by a reference
walk R. The jump across the barrier costs at most two. -/
theorem barrier (W R : ℕ → ℝ) {s r : ℝ} {n : ℕ}
    (start : W 0 ≤ s) (jump : ∀ k < n, W (k+1) ≤ W k+2)
    (drift : ∀ k < n, s ≤ W k → W (k+1)-W k ≤ R (k+1)-R k)
    (excursion : ∀ j ≤ n, R n - R j ≤ r) :
    W n ≤ s+2+r := by
  have last (k : ℕ) (hk : k ≤ n) : ∃ j ≤ k, W k ≤ s+2+(R k-R j) := by
    induction k with
    | zero => exact ⟨0, le_rfl, by linarith⟩
    | succ k ih =>
      by_cases h : s ≤ W k
      · obtain ⟨j,hj,hb⟩ := ih (by omega)
        exact ⟨j, by omega, by linarith [drift k hk h]⟩
      · exact ⟨k+1, le_rfl, by linarith [jump k hk]⟩
  obtain ⟨j,hj,h⟩ := last n le_rfl
  linarith [excursion j hj]

/-- S records cumulative fair signs, E counts exceptional hub visits. -/
theorem band (W S E : ℕ → ℝ) {s r b : ℝ} {n : ℕ}
    (start : |W 0| ≤ s) (jump : ∀ k < n, |W (k+1)-W k| ≤ 2)
    (above : ∀ k < n, s ≤ W k →
      W (k+1)-W k ≤ 2*(S (k+1)-S k) + 2*(E (k+1)-E k))
    (below : ∀ k < n, W k ≤ -s →
      W (k+1)-W k ≥ 2*(S (k+1)-S k) - 2*(E (k+1)-E k))
    (signs : ∀ j ≤ n, |S n - S j| ≤ r) (extra : ∀ j ≤ n, E n - E j ≤ b) :
    |W n| ≤ s+2+(2*r+2*b) := by
  rw [abs_le] at start ⊢
  constructor
  · rw [neg_le]
    refine barrier (fun k => -W k) (fun k => -2*S k+2*E k)
      (by linarith) ?_ ?_ ?_
    · intro k hk
      linarith [(abs_le.mp (jump k hk)).1]
    · intro k hk h
      linarith [below k hk (by linarith)]
    · intro j hj
      linarith [(abs_le.mp (signs j hj)).1, extra j hj]
  · refine barrier W (fun k => 2*S k+2*E k) start.2 ?_ ?_ ?_
    · intro k hk
      linarith [(abs_le.mp (jump k hk)).2]
    · intro k hk h
      linarith [above k hk h]
    · intro j hj
      linarith [(abs_le.mp (signs j hj)).2, extra j hj]

theorem split_margin {s t e m : ℝ} (size : m = s+2*t+e)
    (he : 0 ≤ e) (edge : e ≤ 1) (hs : e+1 ≤ s) (ht : 0 ≤ t) :
    s*t-1 ≤ m*(s-e)-s^2 := by
  rw [size]
  nlinarith [mul_nonneg (by linarith : 0 ≤ s-2*e) ht]

/-- The final imbalance band forces a strict modularity gain. -/
theorem large_split {x y i j s t e m : ℝ} (hm : 0 < m)
    (size : m = s+2*t+e) (he : 0 ≤ e) (edge : e ≤ 1)
    (hs : e+1 ≤ s) (ht : 16 ≤ t) (base : |x-y| ≤ s)
    (width : |x-y+2*(i-j)| ≤ s+√t) :
    t+e < (m+(x-y+i-j))*(m-(x-y+i-j))/(2*m) := by
  apply (split_criterion hm size _).mpr
  rw [abs_le] at base width
  have hu : |x-y+i-j| ≤ s+√t/2 := by rw [abs_le]; constructor <;> linarith
  have hub : (x-y+i-j)^2 ≤ (s+√t/2)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have tt : 0 ≤ t := by linarith
  have sq := Real.sq_sqrt tt
  have big : 4 ≤ √t := by nlinarith [Real.sqrt_nonneg t]
  have margin : 4*√t ≤ t := by nlinarith
  linarith [split_margin size he edge hs tt, mul_le_mul_of_nonneg_left margin
    (by linarith : 0 ≤ s), mul_le_mul_of_nonneg_right (by linarith : 1 ≤ s) tt]

/-- With bounded t, direct the next shared visitor to b on a tie and
to a when behind and eligible by volume. -/
theorem balance_step {x y t e a b i j : ℕ} (order : y ≤ x) (ha : a ≤ x) (hb : b ≤ y)
    (more : i+j < t) (low : i ≤ j) (high : j ≤ i+max 1 (x-y)) :
    let m := x+y+2*t+e
    let va := x+t+e+a+2*i
    let vb := y+t+e+b+2*j
    if i < j ∧ va ≤ m then i+1 ≤ j ∧ j ≤ i+1+max 1 (x-y)
    else vb ≤ m ∧ i ≤ j+1 ∧ j+1 ≤ i+max 1 (x-y) := by
  dsimp
  split <;> omega

theorem small_split {x y i j t e : ℕ} (order : y ≤ x) (edge : e ≤ 1)
    (surplus : e+1 ≤ x+y) (shared : 1 ≤ t)
    (low : i ≤ j) (high : j ≤ i+max 1 (x-y)) :
    let m : ℝ := ↑x+y+2*t+e
    (t : ℝ)+e < (m+(x-y+i-j : ℝ))*(m-(x-y+i-j : ℝ))/(2*m) := by
  dsimp
  have ht : (1 : ℝ) ≤ t := by exact_mod_cast shared
  have he : (e : ℝ) ≤ 1 := by exact_mod_cast edge
  have hs : (e : ℝ)+1 ≤ (x : ℝ)+y := by exact_mod_cast surplus
  have hl : (i : ℝ) ≤ j := by exact_mod_cast low
  have hj : (j : ℝ) ≤ 2*(x : ℝ)+i := by
    exact_mod_cast (show j ≤ 2*x+i by omega)
  apply (split_criterion (by linarith [Nat.cast_nonneg (α := ℝ) e]) rfl _).mpr
  have hu : |(x : ℝ)-y+i-j| ≤ (x : ℝ)+y := by
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) y]
  have hub : ((x : ℝ)-y+i-j)^2 ≤ ((x : ℝ)+y)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
  nlinarith only [hub, ht, he, Nat.cast_nonneg (α := ℝ) e,
    mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ (t : ℝ))]

end Leiden.Modularity.Cover
