module

public import Leiden.Ballot

@[expose] public section

namespace Leiden
noncomputable section

/-- t,s,d count vertices already visited from each of the three classes.
The two communities can each contain at most one additional vertex,
the as yet unvisited target of the corresponding seed move. -/
structure Front where
  t : ℕ
  s : ℕ
  d : ℕ
  ct : ℕ
  cs : ℕ
  bd : ℕ
  bs : ℕ

def Front.valid (q : Front) : Prop :=
  4 ≤ q.t ∧ 2 ≤ q.d ∧ q.ct+q.cs ≤ 1 ∧ q.bd+q.bs ≤ 1 ∧
  2 ≤ q.d+q.bd+q.bs ∧ q.d+2 ≤ q.t+q.s ∧ q.s+2 ≤ q.t+q.d

def Front.a (q : Front) := q.t+q.ct+q.s+q.cs
def Front.b (q : Front) := q.d+q.bd+q.bs

/-- Subtract the visiting vertex, when already a member of its intended
block. Scores to another singleton are at most one. -/
def Front.forced (q : Front) (r : ℝ) : Prop :=
  (1 < (q.a:ℝ)-1 ∧ (q.bs:ℝ)-r*(q.d+q.bd) < (q.a:ℝ)-1) ∧
  (1 < (q.a:ℝ) ∧ (q.b:ℝ) < q.a) ∧
  (1 ≤ (q.a:ℝ)-1 ∧ (q.b:ℝ) ≤ (q.a:ℝ)-1) ∧
  (1 < (q.b:ℝ) ∧ (q.s:ℝ)+q.cs-r*(q.t+q.ct) < q.b) ∧
  (1 ≤ (q.b:ℝ)-1 ∧ (q.s:ℝ)+q.cs-r*(q.t+q.ct) ≤ (q.b:ℝ)-1)

theorem queue_scores {q : Front} {r : ℝ} (hv : q.valid) (hr : 1 ≤ r) :
    q.forced r := by
  rcases hv with ⟨ht,hd,hc,he,hb,h₁,h₂⟩
  have ht' : 4 ≤ (q.t:ℝ) := by exact_mod_cast ht
  have hd' : 2 ≤ (q.d:ℝ) := by exact_mod_cast hd
  have hc' : (q.ct:ℝ)+q.cs ≤ 1 := by exact_mod_cast hc
  have he' : (q.bd:ℝ)+q.bs ≤ 1 := by exact_mod_cast he
  have hb' : 2 ≤ (q.d:ℝ)+q.bd+q.bs := by exact_mod_cast hb
  have h₁' : (q.d:ℝ)+2 ≤ (q.t:ℝ)+q.s := by exact_mod_cast h₁
  have h₂' : (q.s:ℝ)+2 ≤ (q.t:ℝ)+q.d := by exact_mod_cast h₂
  have hT := mul_le_mul_of_nonneg_right hr (show 0 ≤ (q.t:ℝ)+q.ct by positivity)
  have hD := mul_le_mul_of_nonneg_right hr (show 0 ≤ (q.d:ℝ)+q.bd by positivity)
  simp only [Front.forced, Front.a, Front.b, Nat.cast_add]
  have z1 := Nat.cast_nonneg (α:=ℝ) q.ct
  have z2 := Nat.cast_nonneg (α:=ℝ) q.cs
  have z3 := Nat.cast_nonneg (α:=ℝ) q.bd
  have z4 := Nat.cast_nonneg (α:=ℝ) q.bs
  have z5 := Nat.cast_nonneg (α:=ℝ) q.s
  repeat' apply And.intro
  all_goals linarith

/-- An extra target can disappear from the list of unvisited vertices
only when that vertex is visited. The S target of B moves to A then. -/
inductive Visit : Front → Front → Prop where
  | t (q : Front) (e : ℕ) (he : e ≤ q.ct) :
      Visit q {q with t := q.t+1, ct := q.ct-e}
  | d (q : Front) (e : ℕ) (he : e ≤ q.bd) :
      Visit q {q with d := q.d+1, bd := q.bd-e}
  | s (q : Front) (e f : ℕ) (he : e ≤ q.cs) (hf : f ≤ q.bs) (hef : e+f ≤ 1) :
      Visit q {q with s := q.s+1, cs := q.cs-e, bs := q.bs-f}

theorem preserve_front {q z : Front} (hv : q.valid) (hvz : Visit q z)
    (h₁ : z.d+2 ≤ z.t+z.s) (h₂ : z.s+2 ≤ z.t+z.d)
    : z.valid := by
  cases hvz <;> simp only [Front.valid] at * <;> omega

/-- The two seed partners may be of either allowable type.
Use the queue prefix TTTTTDD to ensure two D visits before any S. -/
def seedChance (k h : ℕ) : ℝ :=
  let N := 3*(k:ℝ)+h
  ((k:ℝ)/N)*(((k:ℝ)-1)/(N-1))*(((k:ℝ)-2)/(N-2))*
    (((k:ℝ)-3)/(N-3))*(((k:ℝ)-4)/(N-4))*(((k:ℝ)+h)/(N-5))*(((k:ℝ)+h-1)/(N-6))

theorem seed_probability {k h : ℕ} (hk : 20 ≤ k) (hh : 1 ≤ h) (hb : 4*h ≤ k) :
    (1/4:ℝ)^7 ≤ seedChance k h := by
  have hk' : (20:ℝ) ≤ k := by exact_mod_cast hk
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hb' : (4:ℝ)*h ≤ k := by exact_mod_cast hb
  unfold seedChance
  dsimp only
  rw [show (1/4:ℝ)^7 = 1/4 * (1/4) * (1/4) * (1/4) * (1/4) * (1/4) * (1/4) by norm_num]
  have he (a b : ℝ) (ha : 0 < b) (hg : b ≤ 4*a) : 1/4 ≤ a/b := by
    rw [le_div_iff₀ ha]; linarith
  have mul {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
      (hab : a ≤ b) (hcd : c ≤ d) : a*c ≤ b*d :=
    mul_le_mul hab hcd hc.le (ha.le.trans hab)
  repeat' first | apply he <;> linarith
                | apply mul (by norm_num) (by norm_num)

def entryEvent (k h : ℕ) : ℝ :=
  seedChance k h * safe (k-h-1) (k+h-1) (3*k+h-7) (k-5) k (k+h-2)

theorem entry_bound {k h : ℕ} (hk : 20 ≤ k) (hh : 1 ≤ h) (hb : 4*h ≤ k) :
    (1/49152:ℝ) ≤ entryEvent k h := by
  have hs := seed_probability hk hh hb
  have hq := suffix_probability hk hh hb
  unfold entryEvent
  rw [show (1/49152:ℝ) = (1/4:ℝ)^7 * (1/3) by norm_num]
  exact mul_le_mul hs hq (by norm_num) (by linarith)

end
end Leiden
