module

public import Leiden.Delay

@[expose] public section

/-!
A finite reduction of the maximum-degree example. Inputs are volume
data, per-cut estimates and a sequence of adaptive refinements. The
conclusion is a lower bound on the full mean from the specified entry
event. No escape-rate or tail lower bound is assumed.
-/
namespace Leiden.Modularity
noncomputable section
open Real

structure Core where
  S : ℝ
  B : ℝ
  J : ℝ
  d : ℝ
  M : ℝ
  r : ℕ
  rp : 0 < r
  mp : 0 < M
  dp : 0 ≤ d
  bp : 0 ≤ B

def Core.t (C : Core) : ℝ := 10 * ↑(12*C.r : ℕ)

structure Scale (C : Core) : Prop where
  low : C.t/200 ≤ base C.S C.B C.J C.d C.t C.M
  high : base C.S C.B C.J C.d C.t C.M ≤ C.t/50
  cost : 45/10 ≤ C.d*(C.S+C.B-C.d*C.t)/C.M
  parent : C.d*(C.S+C.d*C.t) ≤ 28/10*C.M

/-- Rounded destinations within the two parents, including fresh
destinations. The case with no moved core vertex has value zero. -/
inductive Mode where
  | forward | tips | tipsSplit | hubSplit | reverse | zero

def rounded (C : Core) (x : ℝ) : Mode → ℝ
  | .forward => take C.S C.B C.J C.d C.t C.M x
  | .tips => gain 0 (4*x) (C.d*x) (C.S+C.d*C.t) C.B C.M
  | .tipsSplit => gain 0 (4*x) (C.d*x) (C.S+C.d*C.t) 0 C.M
  | .hubSplit => gain 0 (4*(C.t-x)) (C.S+C.d*x) (C.S+C.d*C.t) 0 C.M
  | .reverse => gain C.J 0 C.B C.B (C.S+C.d*C.t) C.M
  | .zero => 0

theorem mode_sign {C : Core} (hs : Scale C) {x : ℝ} (hx : 0 ≤ x)
    (hu : x ≤ C.t) (m : Mode) (h : 0 < rounded C x m) : m = .forward := by
  have tp : 0 < C.t := by have hr := C.rp; unfold Core.t; positivity
  cases m <;> simp only [rounded] at h
  · rfl
  · linarith [tips_alone C.mp C.dp C.bp hx hs.parent]
  · linarith [tips_alone C.mp C.dp le_rfl hx hs.parent]
  · linarith [split_full C.mp hu hs.parent]
  · linarith [reverse C.mp tp hs.high hs.cost]
  · linarith

/-- Feasible strict move after a refinement with i stays. The error
terms are before rounding. A component outside the two parents is
handled separately by the clique cut argument in the paper. -/
structure Move (C : Core) (i : ℕ) where
  m : Mode
  x : ℝ
  h : ℝ
  e : ℝ
  minority : ℝ
  cells : ℝ
  cut : ℝ
  seedCut : ℝ
  err : ℝ
  actual : ℝ
  hx : 0 ≤ x
  hu : x ≤ C.t
  hh : 0 ≤ h
  he : 0 ≤ e
  he' : 0 ≤ minority
  hround : h ≤ 20000 * cells + minority
  hin : 20000 * minority/2 + (20000:ℝ)^2 * cells/2 ≤ cut
  hseed : 2*e-2*h ≤ seedCut
  herr : err ≤ 8200*h+e/10
  hgain : actual ≤ rounded C x m - cut - seedCut + err
  hpos : 0 < actual
  capacity : m = .forward → C.t ≤ i + x + 4*120*h

theorem move_certificate {C : Core} (hs : Scale C) {i : ℕ} (u : Move C i) :
    CanEscape C.S C.B C.J C.d C.M C.t i := by
  have hc := blowup (K:=(20000:ℝ)) (by norm_num) u.hround u.hin
  have h := rounding u.hh u.he
    (by linarith only [hc] : 10000*u.h ≤ u.cut) u.hseed u.herr u.hgain
  have hf := mode_sign hs u.hx u.hu u.m (by linarith [u.hpos,u.hh,u.he])
  rw [hf, rounded] at h
  exact ⟨u.x,u.h,u.e,u.actual,u.hx,u.hh,u.he,u.hpos,h,u.capacity hf⟩

/-- Inverse temperature θ is expressed in H units. alive j is the
unconditional mass of paths entering the designated partition and
surviving j attempts. The total waiting time can include other paths. -/
theorem bounded_convergence {C : Core} (hs : Scale C) {θ mean : ℝ}
    (ht : 0 ≤ θ) (attempt : ℕ → Trials (cap (exp (θ/8))) (10*(12*C.r)))
    (esc : ℕ → ℕ → ℝ) (he : ∀ j i, esc j i ≤ 1)
    (hw : ∀ j i, 0 < esc j i → Nonempty (Move C i))
    (alive tail : ℕ → ℝ) (ha : ∀ j, 0 ≤ alive j)
    (entry : exp (-15*C.r) ≤ alive 0)
    (step : ∀ j, alive j - alive (j+1) = (attempt j).avg (esc j) * alive j)
    (dom : ∀ j, alive j ≤ tail j) (me : HasSum tail mean) :
    C.t/200 ≤ take C.S C.B C.J C.d C.t C.M 0 ∧
    exp ((C.r:ℝ)*(3+12*θ)) ≤ mean := by
  refine ⟨by rw [planted]; exact hs.low, bounded_mean ht me ?_⟩
  let p := exp (-(↑(12*C.r) : ℝ)*(3/2+θ))
  have hp : p ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
  have hb (j : ℕ) : alive j - alive (j+1) ≤ p * alive j := by
    rw [step]
    apply mul_le_mul_of_nonneg_right _ (ha j)
    exact escape_rate C.mp ht hs.high hs.cost
      (attempt j) (esc j) (he j) (fun i hi => move_certificate hs (hw j i hi).some)
  exact fun j => (survival alive hp entry hb j).trans (dom j)

end
end Leiden.Modularity
