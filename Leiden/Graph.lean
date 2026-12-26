module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
The graph is the complete join of a k-clique S to two disjoint cliques
T and D of sizes k and k+h. Pair gains are divided by (1-γ).
Thus edges contribute 1 and nonedges contribute -r for r = γ/(1-γ).
-/
namespace Leiden
noncomputable section
open Finset

inductive Kind where | t | s | d deriving DecidableEq

def pair (r : ℝ) (i j : Kind) : ℝ :=
  match i, j with
  | .t, .d | .d, .t => -r
  | _, _ => 1

/-- Signed pair sum of disjoint sets in the count representation (T,S,D). -/
def cross (r t s d a b c : ℝ) : ℝ :=
  t * (a + b + pair r .t .d * c) +
  s * (a + b + c) + d * (pair r .d .t * a + b + c)

/-- Quality of a block, scaled as in the header. -/
def quality (r t s d : ℝ) : ℝ :=
  ((t+s+d)*(t+s+d-1))/2 - (1+r)*t*d

theorem merge_gain (r t s d a b c : ℝ) :
    quality r (t+a) (s+b) (d+c) - quality r t s d - quality r a b c =
      cross r t s d a b c := by
  simp only [quality, cross, pair]
  ring

def gain (r k h u x : ℝ) : ℝ :=
  (u-r*x)*(k+h) - (u+x)*(2*k-u-x)

theorem move_to_D (r k h u x : ℝ) :
    quality r (k-x) (k-u) 0 + quality r x u (k+h) -
    (quality r k k 0 + quality r 0 0 (k+h)) = gain r k h u x := by
  unfold quality gain
  ring

theorem move_from_D {r k h y : ℝ} (hr : 1 ≤ r) (hk : 0 ≤ k) (hy : 0 ≤ y)
    (hyk : y ≤ k+h) :
    quality r k k y + quality r 0 0 (k+h-y) ≤
    quality r k k 0 + quality r 0 0 (k+h) := by
  unfold quality
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) hk) hy,
    mul_nonneg hy (sub_nonneg.mpr hyk)]

theorem split_clique {z y : ℝ} (hy : 0 ≤ y) (hz : y ≤ z) :
    y*(y-1)/2 + (z-y)*(z-y-1)/2 ≤ z*(z-1)/2 := by
  nlinarith [mul_nonneg hy (sub_nonneg.mpr hz)]

theorem planted_gain (r k h : ℝ) : gain r k h k 0 = k*h := by
  unfold gain
  ring

/-- Any improving block misses fewer than h S vertices and takes fewer
than h T vertices. This includes mixed blocks of every possible size. -/
theorem improvement_shape {r k h u x : ℝ} (hr : 1 ≤ r) (hh : 0 ≤ h)
    (hu : 0 ≤ u) (huk : u ≤ k) (hx : 0 ≤ x) (hxk : x ≤ k)
    (hp : 0 < gain r k h u x) : k < u+h ∧ x < h := by
  have hrx := mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) hx)
    (add_nonneg (hu.trans huk) hh)
  unfold gain at hp
  constructor
  · by_contra! hb
    nlinarith [mul_nonneg hu (show 0 ≤ k-u-h by linarith),
      mul_nonneg hx (show 0 ≤ 3*k+h-2*u-x by linarith)]
  · by_contra! hb
    nlinarith [mul_nonneg (sub_nonneg.mpr hxk) (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr huk) (show 0 ≤ h+u+2*x by linarith)]

theorem unique_move {r : ℝ} {k u x : ℕ} (hr : 1 ≤ r) (hk : 0 < k)
    (hu : u ≤ k) (hx : x ≤ k) :
    0 < gain r k 1 u x ↔ u = k ∧ x = 0 := by
  constructor
  · intro hp
    obtain ⟨ha,hb⟩ := improvement_shape hr zero_le_one (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hu) (Nat.cast_nonneg _) (Nat.cast_le.mpr hx) hp
    have ha' : k < u + 1 := by exact_mod_cast ha
    have hb' : x < 1 := by exact_mod_cast hb
    omega
  · rintro ⟨rfl,rfl⟩
    rw [Nat.cast_zero, planted_gain, mul_one]
    exact_mod_cast hk

section Blocks
variable {V : Type*} [DecidableEq V]

/-- A block B of the source clique contains |B ∩ S| universal vertices. -/
def wins (r : ℝ) (k h : ℕ) (S B : Finset V) : Prop :=
  0 < gain r k h #(B ∩ S) #(B \ S)

theorem wins_iff {C S B : Finset V} {r : ℝ} {k : ℕ}
    (hr : 1 ≤ r) (hk : 0 < k) (hc : #C = 2*k) (hs : S ∈ C.powersetCard k)
    (hb : B ⊆ C) : wins r k 1 S B ↔ B = S := by
  obtain ⟨hsc,hsk⟩ := mem_powersetCard.mp hs
  have hi : #(B ∩ S) ≤ k := hsk ▸ card_le_card inter_subset_right
  have hd : #(B \ S) ≤ k := by
    have he := card_le_card (sdiff_subset_sdiff hb (Subset.refl S))
    rw [card_sdiff_of_subset hsc,hc,hsk] at he
    omega
  unfold wins
  rw [Nat.cast_one, unique_move hr hk hi hd]
  constructor
  · rintro ⟨ha,hz⟩
    have hbs := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
    have ht := card_sdiff_add_card_inter B S
    exact eq_of_subset_of_card_le hbs (by omega)
  · rintro rfl
    simp [hsk]

end Blocks
end
end Leiden
