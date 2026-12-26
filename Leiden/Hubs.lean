module

public import Leiden.Waiting

@[expose] public section

namespace Leiden.Modularity.Hubs
noncomputable section

/-- Gap in units k/80, with xk shared and yk private leaves excluded. -/
def g (a b j x y : ℝ) := 80*(j-x-y)-(a-2*x-y)*(b-2*x-y)
def main (x y : ℝ) := g 25 23 7 x y

theorem exact_move {k x y : ℝ} (hk : 0 < k) :
    gain (7*k) ((x+y)*k) ((25-2*x-y)*k) (25*k) (23*k) (80*k) =
      main x y * k / 80 := by
  unfold main g gain
  field_simp
  ring

theorem square (x y : ℝ) :
    main x y = 1-4*(x-2)^2-32*y-4*x*y-y^2 := by unfold main g; ring

theorem target {k : ℝ} (hk : 0 < k) :
    main 2 0*k/80/(40*k) = 1/3200 := by
  rw [square]
  field_simp
  ring

theorem threshold {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : 0 < main x y) :
    3/2 < x ∧ y < 1/32 := by
  rw [square] at hg
  have h : 0 < 1-4*(x-2)^2-32*y := by nlinarith [mul_nonneg hx hy,sq_nonneg y]
  constructor
  · by_contra! he
    nlinarith
  · nlinarith [sq_nonneg (x-2)]

theorem other {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    g 25 32 (2-x) x y ≤ -640 ∧
    g 23 25 (7-x) x y ≤ -15 ∧ g 32 25 2 0 y ≤ -640 := by
  unfold g
  constructor
  · nlinarith [sq_nonneg (2*x+y)]
  constructor
  · nlinarith [sq_nonneg (2*x+y)]
  · nlinarith [sq_nonneg y]

theorem eligible {v t : ℝ} (hv : v ≤ 32) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    1/5 ≤ 1-t*v/80 := by nlinarith

theorem tip_score {v : ℝ} (hv : v ≤ 25) : 3/8 ≤ 1-2*v/80 := by linarith

/-- Limit comparisons along the queue for every visited proportion. -/
theorem prefix_margins {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    2 ≤ (17+15*p)-(15+10*p) ∧ 2 ≤ (15+10*p)-(8+15*p) ∧
    1 ≤ (8*p-15*(10*p)/80) - (7*p-15*(8+15*p)/80) ∧
    1 ≤ (8*p-8*(15*p)/80) - (0-8*(15+10*p)/80) ∧
    1 ≤ (15*p-17*(15*p)/80) - (2*p-17*(15+10*p)/80) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

open Real in
theorem three_delay {k : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (t : Trials (cap (exp (θ/6))) (4*k)) (esc : ℕ → ℝ) (he : ∀ i, esc i ≤ 1)
    (hw : ∀ i, 0 < esc i → ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
        0 < main x y ∧ 2*k*x ≤ (i:ℝ)) :
    t.avg esc ≤ (7/8)^k * exp (-(k:ℝ)*θ/2) := by
  apply le_trans (t.mono ?_) (three_hubs hθ t)
  intro i
  split
  · exact he i
  · next hi =>
    by_contra! h
    obtain ⟨x,y,hx,hy,hg,hs⟩ := hw i h
    have ht := (threshold hx hy hg).1
    have h' : 3*(k:ℝ) ≤ i := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    exact hi (by exact_mod_cast h')

end
end Leiden.Modularity.Hubs
