module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Leiden

@[expose] public section

/-!
# Finite bounds for Leiden refinement

A local move transfers a subset of one community to another, possibly empty.
Quality is the sum of within-community pair scores. Refinement exposes a move
only if its vertices survive as a union of blocks. The first results concern
the growth of such a block and the probability of exposing a hidden set.

The cubic construction uses a constrained permutation of slots and a finite
waiting experiment. A marked center represents a pair that refinement forces
across a cut. The experiment counts only successful entry followed by missed
attempts. The cubic graph and its coupling to the full queue are in the
manuscript. All probabilities here are finite sums.
-/

namespace LeidenBounds
open Finset Real
noncomputable section

/-- Every profitable transfer contains a witness for the same destination
or a fresh one. Each proper nonempty part is eligible and can grow with
score at least the witness gain divided by twice the remaining size. -/
theorem seedGrowth {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (hw : ∀ x y, w x y = w y x) (A B Z : Finset V) (hz : Z ⊆ A)
    (hg : 0 < (∑ x ∈ Z, ∑ y ∈ B, w x y) - ∑ x ∈ Z, ∑ y ∈ A \ Z, w x y) :
    ∃ X ⊆ Z, X.Nonempty ∧ ∃ D, (D = B ∨ D = ∅) ∧
      let g := (∑ x ∈ X, ∑ y ∈ D, w x y) - ∑ x ∈ X, ∑ y ∈ A \ X, w x y
      0 < g ∧ ∀ Y ⊂ X, Y.Nonempty →
        0 ≤ (∑ x ∈ Y, ∑ y ∈ A \ Y, w x y) ∧
        g ≤ 2 * (∑ x ∈ X \ Y, ∑ y ∈ Y, w x y) ∧
        ∃ u ∈ X \ Y, g ≤ 2 * ((X \ Y).card : ℝ) * ∑ y ∈ Y, w u y := by
  exact Leiden.General.quantitative_witness w hw hz hg

/-- The density inequality for a locally stable CPM community in a graph
of cycle rank b gives this explicit upper root. -/
theorem cycleRank {γ b k : ℝ} (hg : 0 < γ)
    (hd : γ*k*(k-1) ≤ 2*(b+k-1)) :
    k ≤ (γ+2+Real.sqrt ((2-γ)^2+8*γ*b))/(2*γ) := by
  exact Leiden.General.cycle_root hg hd

/-- In the seven-vertex example, x is the weight of an adjacent singleton.
The recurrence allows a level on which every visitor stays. -/
theorem renewal (x p : ℝ) (hx : 0 < x)
    (eqn : let a := 1/(1+2*x)
           let b := 1/(1+x^2)
           p = (1-a)*(b+a*(1+b)/2+a^2)/3 + a^3*p) :
    p = (2*x^3+11*x^2+12*x+6)/(6*(x^2+1)*(4*x^2+6*x+3)) ∧
    12*x-48 < 1/p ∧ (x = exp 50 → (148:ℝ)*10^19 < (1/42)*(1/p)) := by
  have hp := Leiden.Seven.renewal (p := p) hx eqn
  refine ⟨hp, hp.symm ▸ Leiden.Seven.reciprocal_bound hx, ?_⟩
  intro he
  rw [hp, he]
  exact Leiden.Seven.cold_example

open scoped Classical in
/-- An entire nested refinement history on 2k vertices can expose only
the stated number of hidden k-sets. The gain has edge score 1 and nonedge
score negative r. At excess h = 1 only two sets can be exposed. -/
theorem hiddenSets {V : Type*} [DecidableEq V] (C : Finset V)
    (H : Finset (Finset V)) (r : ℝ) (k h : ℕ)
    (hr : 1 ≤ r) (hk : 0 < k) (hh : 4*h ≤ k) (size : C.card = 2*k)
    (sub : ∀ B ∈ H, B ⊆ C)
    (nested : ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) :
    let good := fun s : ℕ => (C.powersetCard k).filter fun S =>
      ∃ B ∈ H, let u : ℝ := (B ∩ S).card
               let x : ℝ := (B \ S).card
               0 < (u-r*x)*(k+s : ℝ) - (u+x)*(2*k-u-x)
    (good 1).card ≤ 2 ∧
      (good h).card ≤ 4*h * ∑ j ∈ range (2*h+1), (2*k).choose j := by
  intro good
  have e (s : ℕ) : good s = Leiden.hits C r k s H := by
    unfold good Leiden.hits
    apply Finset.filter_congr
    intro S _
    rfl
  rw [e, e]
  exact ⟨Leiden.hit_cap hr hk size ⟨sub,nested⟩, Leiden.robust_cap hr hk hh size ⟨sub,nested⟩⟩

open scoped Classical in
/-- Degree threshold reduction for centered cuts. For α = p/q, add a
disjoint bipartite graph on cyclic offsets 0 through d-1. The output
has maximum degree at most αn/2 + n^ε and strictly positive singleton
costs. Every strict cut threshold z is preserved, including z = 0. -/
theorem padding {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V)
    (p q : ℕ) (hp : 0 < p) (hpq : p < q) (ε : ℝ) (he : 0 < ε) :
    let α := (p : ℝ) / q
    let u := Fintype.card V
    let t := (u+1)^⌈1/ε⌉₊
    let N := q*t-u
    let d := p*t
    let n := u+2*N
    ∃ H : SimpleGraph (Fin N ⊕ Fin N),
      (∀ i j, ¬ H.Adj (.inl i) (.inl j) ∧ ¬ H.Adj (.inr i) (.inr j) ∧
        (H.Adj (.inl i) (.inr j) ↔ (j-i).val < d)) ∧
      H.IsRegularOfDegree d ∧
      let G := J ⊕g H
      G.maxDegree = d ∧ (d : ℝ) ≤ α*n/2 + (n : ℝ)^ε ∧ (d : ℝ) < α*((n : ℝ)-1) ∧
      ∀ z : ℝ,
        (∃ X : Finset V, α*X.card*((u : ℝ)-X.card) -
          (∑ i ∈ X, ∑ j ∈ Xᶜ, if J.Adj i j then (1 : ℝ) else 0) < z) ↔
        (∃ Y : Finset (V ⊕ (Fin N ⊕ Fin N)), α*Y.card*((n : ℝ)-Y.card) -
          (∑ i ∈ Y, ∑ j ∈ Yᶜ, if G.Adj i j then (1 : ℝ) else 0) < z) := by
  intro α u t N d n
  obtain ⟨big, hu, hd, deg, cap, safe⟩ := Leiden.Padding.parameters u p q hp hpq ε he
  let : NeZero N := ⟨(show 0 < N from Nat.zero_lt_of_lt big).ne'⟩
  have reg := Leiden.Padding.cyclic_regular hd
  refine ⟨Leiden.Padding.cyclic N d, fun _ _ => ⟨id, id, Iff.rfl⟩, reg, ?_⟩
  intro G
  refine ⟨Leiden.Padding.maxDegree_sum J reg hu, cap, safe, ?_⟩
  intro z
  have cuts := Leiden.Padding.cyclic_cut (α := α) (by unfold α; positivity) J hd deg z
  have order : Fintype.card (V ⊕ (Fin N ⊕ Fin N)) = n := by simp [n, u, two_mul]
  unfold Leiden.Padding.cost at cuts
  rw [order] at cuts
  exact cuts

/-- The unnormalized modularity move identity, with M the total volume. -/
theorem modularityGain {V : Type*} [DecidableEq V] (a : V → V → ℝ) (d : V → ℝ)
    (M : ℝ) (A B X : Finset V) (hx : X ⊆ A) :
    let w := fun i j => a i j - d i * d j / M
    let v := fun S : Finset V => ∑ i ∈ S, d i
    (∑ i ∈ X, ∑ j ∈ B, w i j) - (∑ i ∈ X, ∑ j ∈ A \ X, w i j) =
      (∑ i ∈ X, ∑ j ∈ B, a i j) - (∑ i ∈ X, ∑ j ∈ A \ X, a i j) +
        v X * (v A - v B - v X) / M := by
  exact Leiden.Modularity.move a d M A B X hx

/-- For a vertex cover of size two, a bounded sign excursion with
few exceptional hub visits forces a strictly profitable split when
the number t of shared neighbors is large. -/
theorem coverSplit (W S E : ℕ → ℝ) {n : ℕ} {x y i j s t e m b : ℝ}
    (hm : 0 < m) (size : m = s+2*t+e) (he : 0 ≤ e) (edge : e ≤ 1)
    (hs : e+1 ≤ s) (ht : 16 ≤ t) (base : |x-y| ≤ s)
    (start : |W 0| ≤ s) (jump : ∀ k < n, |W (k+1)-W k| ≤ 2)
    (above : ∀ k < n, s ≤ W k →
      W (k+1)-W k ≤ 2*(S (k+1)-S k) + 2*(E (k+1)-E k))
    (below : ∀ k < n, W k ≤ -s →
      W (k+1)-W k ≥ 2*(S (k+1)-S k) - 2*(E (k+1)-E k))
    (signs : ∀ l ≤ n, |S n - S l| ≤ √t/4) (extra : ∀ l ≤ n, E n - E l ≤ b)
    (slack : 4+4*b ≤ √t) (terminal : W n = x-y+2*(i-j)) :
    t+e < (m+(x-y+i-j))*(m-(x-y+i-j))/(2*m) := by
  apply Leiden.Modularity.Cover.large_split hm size he edge hs ht base
  rw [← terminal]
  linarith [Leiden.Modularity.Cover.band W S E start jump above below signs extra]

/-- Each chunk has 32 outgoing and 32 incoming slots. Labels can repeat
at most r times per list. A single permutation avoids forbidden pairs,
uses each unordered label pair at most once, and expands every small
chunk set. On paths of 128 vertices the boundary includes consecutive
steps and the assigned links from positions 1 to 32 to positions 33 to 64. -/
theorem constrainedExpansion {C V : Type} [Fintype C] [DecidableEq C] [DecidableEq V]
    (L R : C × Fin 32 → V) (F : V → Finset V) (b r : ℕ)
    (loops : ∀ u, u ∈ F u) (sym : ∀ u v, u ∈ F v → v ∈ F u)
    (degree : ∀ u, (F u).card ≤ b)
    (left : ∀ u, (univ.filter fun a => L a = u).card ≤ r)
    (right : ∀ u, (univ.filter fun a => R a = u).card ≤ r)
    (size : 20*(b+2*r)*r ≤ Fintype.card (C × Fin 32)) :
    ∃ p : Equiv.Perm (C × Fin 32),
      (∀ i, R (p i) ∉ F (L i) ∧ ∀ j, i ≠ j →
        ¬ ((L i = L j ∧ R (p i) = R (p j)) ∨ (L i = R (p j) ∧ R (p i) = L j))) ∧
      (∀ U : Finset C, 2*U.card ≤ Fintype.card C →
        let T := U ×ˢ (univ : Finset (Fin 32))
        2*U.card ≤ (T.filter fun a => p a ∉ T).card) ∧
      (∀ X : C × Fin 128 → Bool,
        let side := fun b => (univ.filter fun i => X i = b).card
        let steps := (univ.filter fun i : C × Fin 127 =>
          X (i.1,i.2.castSucc) ≠ X (i.1,i.2.succ)).card
        let links := (univ.filter fun i : C × Fin 32 =>
          X (i.1, ⟨i.2.val+1, Nat.lt_trans (Nat.add_lt_add_right i.2.isLt 1) (by decide)⟩) ≠
            X ((p i).1, ⟨(p i).2.val+33, Nat.lt_trans (Nat.add_lt_add_right (p i).2.isLt 33) (by decide)⟩)).card
        min (side true) (side false) ≤ 30000*(steps + links)) := by
  let d : Leiden.PortPlacement.Plan (C × Fin 32) V :=
    ⟨L,R,F,loops,sym,b,r,degree,left,right,size⟩
  obtain ⟨p,hp,ex⟩ := Leiden.PortPlacement.exists_expander d
  exact ⟨p,hp,ex,fun X => Leiden.SideCuts.vertex_expansion X ex⟩

/-- Mark each center independently with probability 1/40. Escape requires
few marks in some P i. The lower bound pays for m pair contractions at
penalties p and B priority bits. One finite horizon works uniformly in
the inverse temperature and the entry schedule. -/
theorem finiteDelay (n b : ℝ) (hn : 10^35 ≤ n) (hb : 681*n/10^15 ≤ b)
    (I U : Finset ℕ) (P : ℕ → Finset ℕ) (count : I.card ≤ 2^20)
    (sub : ∀ i ∈ I, P i ⊆ U) (pack : ∀ i ∈ I, b ≤ 50 * (P i).card)
    (bad : Finset ℕ → Bool)
    (few : ∀ S ⊆ U, bad S = true → ∃ i ∈ I, ((S ∩ P i).card : ℝ) < b/10000) :
    let r := ∑ S ∈ U.powerset, if bad S then
      (∏ _i ∈ S, (1/40:ℝ)) * ∏ _i ∈ U \ S, (39/40:ℝ) else 0
    r ≤ exp (-(153*n/10^18)) ∧
    ∃ t : ℕ, ∀ (β : ℝ) (m B : ℕ) (p : ℕ → ℝ),
      20 ≤ β → m ≤ n → (B : ℝ) ≤ n/10^29 → (∀ j < m, p j ≤ 1/128) →
      exp (13*n/10^17) <
        (∏ j ∈ range m, (1 - (1/(1+exp (β*(1-p j))))^2)) *
        ((1/2 : ℝ)^B * ∑ j ∈ range (t+1), (1-r)^j) := by
  intro r
  have risk : r ≤ exp (-(153*n/10^18)) := by
    have h : (I.card : ℝ) ≤ 2^20 := by exact_mod_cast count
    have c : (I.card : ℝ) ≤ exp (n/10^27) := le_trans (by linarith) (add_one_le_exp _)
    apply (Leiden.FiniteWait.cover (by linarith : 0 ≤ b) sub pack bad few).trans
    apply (mul_le_mul_of_nonneg_right c (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp]
    linarith
  obtain ⟨t,ht⟩ := Leiden.FiniteWait.horizon (by linarith : 0 < n)
  exact ⟨risk,t,fun β m B p => ht r β m B p risk⟩

end
end LeidenBounds
