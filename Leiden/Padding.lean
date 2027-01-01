module

public import Leiden.Switch
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Sum

@[expose] public section

/-!
# Degree threshold for negative cuts

The cyclic bipartite graph has degree α(N+u) on shores of size N,
where u is the input order. Its disjoint sum with the input preserves
the minimum centered cut cost.
-/
namespace Leiden.Padding
open Finset
noncomputable section

/-- The cost comparison for cuts oriented towards at most half the added vertices. -/
theorem minimum {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {α : ℝ} (ha : 0 ≤ α) (N : ℕ) (size : Fintype.card W = 2*N)
    (edges : W → W → ℝ) (nonneg : ∀ x y, 0 ≤ edges x y)
    (degree : ∀ x, ∑ y, edges x y ≤ α * (N + (Fintype.card V : ℝ)))
    (L : Finset W) (half : L.card = N)
    (full : ∀ x ∈ L, ∑ y ∈ Lᶜ, edges x y = α * (N + (Fintype.card V : ℝ)))
    (cut : Finset V → ℝ) (z : ℝ) :
    (∀ X : Finset V, z ≤ α * X.card * ((Fintype.card V : ℝ) - X.card) - cut X) ↔
    (∀ (X : Finset V) (Y : Finset W), Y.card ≤ N →
      z ≤ α * (X.card + (Y.card : ℝ)) *
        ((Fintype.card V : ℝ) + Fintype.card W - X.card - Y.card) -
        (cut X + ∑ x ∈ Y, ∑ y ∈ Yᶜ, edges x y)) := by
  constructor
  · intro h X Y hy
    have bound : ∑ x ∈ Y, ∑ y ∈ Yᶜ, edges x y ≤
        (Y.card : ℝ) * (α * (N + (Fintype.card V : ℝ))) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x _ =>
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => nonneg x y)).trans
          (degree x)
    rw [size]
    push_cast
    have slack := mul_nonneg (mul_nonneg ha
      (sub_nonneg.mpr (Nat.cast_le.mpr hy : (Y.card : ℝ) ≤ N)))
      (by positivity : (0 : ℝ) ≤ Y.card + 2*(X.card : ℝ))
    linarith only [h X, bound, slack]
  · intro h X
    have e := h X L half.le
    rw [sum_congr rfl full, sum_const, nsmul_eq_mul, half, size] at e
    push_cast at e
    linarith only [e]

open scoped Classical

variable {V W : Type*} {N d : ℕ}

/-- Join left vertex i to the right vertices at offsets 0 through d-1 modulo N. -/
def cyclic (N d : ℕ) : SimpleGraph (Fin N ⊕ Fin N) where
  Adj
    | .inl i, .inr j | .inr j, .inl i => (j-i).val < d
    | _, _ => False
  symm.symm := by rintro (i | i) (j | j) <;> exact id
  loopless.irrefl := by rintro (i | i) <;> exact id

private theorem offsets (hd : d ≤ N) (e : Equiv.Perm (Fin N)) :
    (∑ i, if (e i).val < d then (1 : ℝ) else 0) = d := by
  rw [Equiv.sum_comp e (fun i => if i.val < d then (1 : ℝ) else 0), sum_boole, Nat.cast_inj]
  refine Eq.trans ?_ (card_range d)
  apply card_bij (fun i _ => i.val)
  · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
  · exact fun _ _ _ _ h => Fin.ext h
  · intro j hj
    have h := mem_range.mp hj
    exact ⟨⟨j, h.trans_le hd⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

/-- Adjacency indicator for counting crossing edges from a specified shore. -/
def edge (G : SimpleGraph V) (i j : V) : ℝ := if G.Adj i j then 1 else 0

private theorem row [Fintype V] (G : SimpleGraph V) (i : V) :
    ∑ j, edge G i j = (G.degree i : ℝ) := by
  simp only [edge, sum_boole, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]

/-- Subtracting a fixed endpoint permutes the residues on either shore. -/
theorem cyclic_regular [NeZero N] (hd : d ≤ N) :
    (cyclic N d).IsRegularOfDegree d := by
  intro v
  rw [← Nat.cast_inj (R := ℝ), ← row, Fintype.sum_sum_type]
  cases v with
  | inl i =>
    rw [← offsets hd (Equiv.subRight i)]
    simp [edge, cyclic, Equiv.subRight]
    exact sum_congr rfl fun _ _ => ite_cond_congr rfl
  | inr j =>
    rw [← offsets hd (Equiv.subLeft j)]
    simp [edge, cyclic, Equiv.subLeft]
    exact sum_congr rfl fun _ _ => ite_cond_congr rfl

variable [Fintype V] [Fintype W]

private theorem row_sum (G : SimpleGraph V) (H : SimpleGraph W) (i : V ⊕ W) :
    ∑ j, edge (G ⊕g H) i j = ((Sum.elim (G.degree ·) (H.degree ·) i : ℕ) : ℝ) := by
  cases i <;> rw [Fintype.sum_sum_type] <;> simp [Sum.elim, ← row, edge]

/-- The added vertices attain the maximum degree of the disjoint sum. -/
theorem maxDegree_sum [Nonempty W] (G : SimpleGraph V) {H : SimpleGraph W}
    (h : H.IsRegularOfDegree d) (hu : Fintype.card V ≤ d) :
    (G ⊕g H).maxDegree = d := by
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    rw [← Nat.cast_le (α := ℝ), ← row, row_sum, Nat.cast_le]
    cases v with
    | inl i => exact (G.degree_lt_card_verts i).le.trans hu
    | inr j => exact (h j).le
  · obtain ⟨j⟩ := ‹Nonempty W›
    have le := (G ⊕g H).degree_le_maxDegree (.inr j)
    rw [← Nat.cast_le (α := ℝ), ← row, row_sum, Nat.cast_le] at le
    exact (h j).ge.trans le

variable [DecidableEq V] [DecidableEq W]

/-- Centered cut cost of the complement instance, with the empty cut allowed. -/
def cost (α : ℝ) (G : SimpleGraph V) (X : Finset V) : ℝ :=
  α * X.card * ((Fintype.card V : ℝ) - X.card) - ∑ i ∈ X, ∑ j ∈ Xᶜ, edge G i j

theorem cost_compl (α : ℝ) (G : SimpleGraph V) (X : Finset V) :
    cost α G Xᶜ = cost α G X := by
  unfold cost
  rw [compl_compl, sum_comm]
  congr 1
  · rw [card_compl, Nat.cast_sub (card_le_univ X)]
    ring
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      if_congr (G.adj_comm j i) rfl rfl

private theorem compl_disjSum (X : Finset V) (Y : Finset W) :
    (X.disjSum Y)ᶜ = Xᶜ.disjSum Yᶜ := by
  ext (i | j) <;> simp

private theorem cost_sum (α : ℝ) (G : SimpleGraph V) (H : SimpleGraph W)
    (X : Finset V) (Y : Finset W) :
    cost α (G ⊕g H) (X.disjSum Y) =
      α * (X.card + (Y.card : ℝ)) *
        ((Fintype.card V : ℝ) + Fintype.card W - X.card - Y.card) -
        ((∑ i ∈ X, ∑ j ∈ Xᶜ, edge G i j) + ∑ i ∈ Y, ∑ j ∈ Yᶜ, edge H i j) := by
  simp only [cost, compl_disjSum, sum_disjSum]
  simp [edge, sub_add_eq_sub_sub]

/-- Orient each cut by its intersection with the added component. -/
private theorem orient (α z : ℝ) (G : SimpleGraph V) (H : SimpleGraph W)
    (size : Fintype.card W = 2*N) :
    (∀ X : Finset V, ∀ Y : Finset W, Y.card ≤ N → z ≤ cost α (G ⊕g H) (X.disjSum Y)) ↔
    (∀ S, z ≤ cost α (G ⊕g H) S) := by
  refine ⟨fun h S => ?_, fun h X Y _ => h _⟩
  rw [← toLeft_disjSum_toRight (u := S)]
  by_cases hy : S.toRight.card ≤ N
  · exact h _ _ hy
  · rw [← cost_compl, compl_disjSum]
    apply h
    rw [card_compl, size]
    omega

/-- The left shore crosses every incident edge of the cyclic graph. -/
private theorem full_left [NeZero N] (hd : d ≤ N) :
    ∃ L : Finset (Fin N ⊕ Fin N), L.card = N ∧
      ∀ x ∈ L, ∑ y ∈ Lᶜ, edge (cyclic N d) x y = (d : ℝ) := by
  let L := (univ : Finset (Fin N)).disjSum (∅ : Finset (Fin N))
  refine ⟨L, by simp [L], ?_⟩
  rintro (i | i) hi
  · refine Eq.trans ?_ ((row _ _).trans (congrArg Nat.cast (cyclic_regular hd (.inl i))))
    unfold L
    rw [compl_disjSum, sum_disjSum, Fintype.sum_sum_type]
    simp [edge, cyclic]
  · simp [L] at hi

/-- Every strict threshold has the same answer on the input and the disjoint sum. -/
theorem cyclic_cut [NeZero N] {α : ℝ} (ha : 0 ≤ α) (G : SimpleGraph V) (hd : d ≤ N)
    (deg : (d : ℝ) = α * (N + (Fintype.card V : ℝ))) (z : ℝ) :
    (∃ X, cost α G X < z) ↔ (∃ S, cost α (G ⊕g cyclic N d) S < z) := by
  have size : Fintype.card (Fin N ⊕ Fin N) = 2*N := by simp [two_mul]
  obtain ⟨L, half, full⟩ := full_left hd
  have rows (i) : ∑ j, edge (cyclic N d) i j = α * (N + (Fintype.card V : ℝ)) := by
    rw [row, cyclic_regular hd i, deg]
  rw [← not_iff_not, not_exists, not_exists]
  simp only [not_lt]
  rw [← orient α z G _ size]
  simp_rw [cost_sum]
  exact minimum ha N size (edge (cyclic N d)) (fun i j => by unfold edge; split <;> simp)
    (fun i => (rows i).le) L half (fun i hi => (full i hi).trans deg)
    (fun X : Finset V => ∑ i ∈ X, ∑ j ∈ Xᶜ, edge G i j) z

/-- Choosing N+u as a multiple of q makes the degree integral. Raising
u+1 to the ceiling of 1/ε ensures that the output order n satisfies
u+1 ≤ n^ε. -/
theorem parameters (u p q : ℕ) (hp : 0 < p) (hpq : p < q) (ε : ℝ) (he : 0 < ε) :
    let α := (p : ℝ) / q
    let t := (u+1)^⌈1/ε⌉₊
    let N := q*t-u
    let d := p*t
    let n := u+2*N
    1 < N ∧ u ≤ d ∧ d ≤ N ∧ (d : ℝ) = α*((N : ℝ)+u) ∧
      (d : ℝ) ≤ α*n/2 + (n : ℝ)^ε ∧ (d : ℝ) < α*((n : ℝ)-1) := by
  intro α t N d n
  have hq : 0 < q := hp.trans hpq
  have ht : u+1 ≤ t := Nat.le_self_pow (Nat.ceil_pos.mpr (by positivity : 0 < 1/ε)).ne' _
  have htd : t ≤ d := by simpa using Nat.mul_le_mul_right t hp
  have hdt : d+t ≤ q*t := by
    simpa [Nat.add_mul] using Nat.mul_le_mul_right t (Nat.succ_le_of_lt hpq)
  have hN : N+u = q*t := Nat.sub_add_cancel (by omega)
  have hbig : 1 < N := by omega
  have htn : t ≤ n := by omega
  have deg : (d : ℝ) = α*((N : ℝ)+u) := by
    rw [← Nat.cast_add, hN]
    unfold d α
    push_cast
    field_simp
  refine ⟨hbig, by omega, by omega, deg, ?_, ?_⟩
  · have scale : (u : ℝ)+1 ≤ (n : ℝ)^ε := by
      calc
        _ = ((u : ℝ)+1)^(1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((u : ℝ)+1)^((⌈1/ε⌉₊ : ℝ)*ε) :=
          Real.rpow_le_rpow_of_exponent_le (by simp) ((div_le_iff₀ he).mp (Nat.le_ceil _))
        _ = (t : ℝ)^ε := by rw [Real.rpow_natCast_mul (by positivity)]; simp [t]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr htn) he.le
    have ha : α ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hpq.le) (by positivity)
    have bound := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) u)
    unfold n at scale ⊢
    push_cast at scale ⊢
    linarith
  · have ha : 0 < α := by unfold α; positivity
    have hn : (1 : ℝ) < N := by exact_mod_cast hbig
    rw [deg]
    apply mul_lt_mul_of_pos_left _ ha
    unfold n
    push_cast
    linarith

end
end Leiden.Padding
