module

public import Leiden.Graph

@[expose] public section

/-!
A shuffled suffix is drawn without replacement. Bound the chance of
ever hitting either of two barriers, without assuming independent draws.
The binomial ratio is a supermartingale, proved by Pascal's rule.
-/
namespace Leiden
noncomputable section
open Nat

def risk (n b L : ℕ) : ℝ := (n.choose (b+L) : ℝ) / (n.choose b : ℝ)

theorem risk_nonneg (n b L : ℕ) : 0 ≤ risk n b L := by unfold risk; positivity

theorem risk_hit {n b L : ℕ} (h : 2*b+L = n) : risk n b L = 1 := by
  have hp : (n.choose b : ℝ) ≠ 0 := by exact_mod_cast (choose_pos (by omega : b ≤ n)).ne'
  unfold risk
  rw [show b+L = n-b by omega, choose_symm (by omega : b ≤ n), div_self hp]

theorem risk_up {n b : ℕ} (L : ℕ) (hb : b ≤ n+1) :
    ((n+1-b:ℕ):ℝ) * risk n b L =
    ((n+1:ℕ):ℝ) * (n.choose (b+L) : ℝ) / ((n+1).choose b : ℝ) := by
  unfold risk
  by_cases h : b ≤ n
  · have hp : (0:ℝ) < n.choose b := by exact_mod_cast choose_pos h
    have hp' : (0:ℝ) < (n+1).choose b := by exact_mod_cast choose_pos hb
    have he := congrArg (fun x : ℕ => (x : ℝ)) (choose_mul_succ_eq n b)
    simp only [Nat.cast_mul] at he
    field_simp
    nlinarith [congrArg (fun x : ℝ => (n.choose (b+L) : ℝ) * x) he]
  · rw [choose_eq_zero_of_lt (by omega : n < b+L)]
    simp

theorem risk_down {n b : ℕ} (L : ℕ) (hb : b ≤ n) :
    ((b+1:ℕ):ℝ) * risk n b L =
    ((n+1:ℕ):ℝ) * (n.choose (b+L) : ℝ) / ((n+1).choose (b+1) : ℝ) := by
  have hp : (0:ℝ) < n.choose b := by exact_mod_cast choose_pos hb
  have hp' : (0:ℝ) < (n+1).choose (b+1) := by exact_mod_cast choose_pos (Nat.succ_le_succ hb)
  have he := congrArg (fun x : ℕ => (x : ℝ)) (add_one_mul_choose_eq n b)
  simp only [Nat.cast_mul] at he
  unfold risk
  field_simp
  nlinarith [congrArg (fun x : ℝ => (n.choose (b+L) : ℝ) * x) he]

theorem risk_step {n b : ℕ} (L : ℕ) (hb : b ≤ n+1) :
    (b:ℝ) * risk n (b-1) L + ((n+1-b:ℕ):ℝ) * risk n b L ≤
    ((n+1:ℕ):ℝ) * risk (n+1) b L := by
  rw [risk_up L hb]
  cases b with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add, choose_zero_right, Nat.cast_one, div_one, risk]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (choose_le_succ n L)) (by positivity)
  | succ b =>
    rw [Nat.succ_sub_one, risk_down L (by omega)]
    unfold risk
    rw [show b.succ+L = (b+L)+1 by omega, choose_succ_succ' n (b+L)]
    simp only [Nat.cast_add]
    apply le_of_eq
    ring

/-- Cost in probability of each unit of initial lead. -/
theorem ratio_pow {n b j : ℕ} (h : 5*(b+j) ≤ 2*n) :
    (n.choose b : ℝ) ≤ (2/3:ℝ)^j * n.choose (b+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he := congrArg (fun x : ℕ => (x:ℝ)) (choose_succ_right_eq n (b+j))
    simp only [Nat.cast_mul] at he
    have hle : 3*((b+j+1:ℕ):ℝ) ≤ 2*((n-(b+j):ℕ):ℝ) := by
      exact_mod_cast (show 3*(b+j+1) ≤ 2*(n-(b+j)) by omega)
    have hp : 0 < ((n-(b+j):ℕ):ℝ) := by exact_mod_cast (show 0 < n-(b+j) by omega)
    have h1 : (n.choose (b+j):ℝ) ≤ 2/3 * n.choose (b+j+1) := by
      apply le_of_mul_le_mul_right _ hp
      nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α:=ℝ) (n.choose (b+j+1)))]
    apply (ih (by omega)).trans
    rw [pow_succ, mul_assoc, ← Nat.add_assoc b j 1]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem initial_risk {n b L j : ℕ} (he : 2*b+L = n+j)
    (hs : j ≤ b) (h : 5*b ≤ 2*n) : risk n b L ≤ (2/3:ℝ)^j := by
  have hp : (0:ℝ) < n.choose b := by exact_mod_cast choose_pos (by omega : b ≤ n)
  unfold risk
  rw [div_le_iff₀ hp, show b+L = n-(b-j) by omega, choose_symm (by omega : b-j ≤ n)]
  have hx := ratio_pow (n:=n) (b:=b-j) (j:=j) (by omega)
  rwa [Nat.sub_add_cancel hs] at hx

/-- Probability both leads stay above the barrier for 'fuel' more draws.
Here t,s,d are counts remaining and L,M are final leads minus one. -/
def safe (L M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0,t,s,d => if t+s+d < 2*d+L ∧ t+s+d < 2*s+M then 1 else 0
  | f+1,t,s,d =>
    if t+s+d < 2*d+L ∧ t+s+d < 2*s+M then
      ((t:ℝ) * safe L M f (t-1) s d + (s:ℝ) * safe L M f t (s-1) d +
        (d:ℝ) * safe L M f t s (d-1)) / ((t+s+d : ℕ) : ℝ)
    else 0

theorem safe_lower (L M f t s d : ℕ) (hn : t+s+d = f)
    (ha : f ≤ 2*d+L) (hb : f ≤ 2*s+M) :
    1 - risk f d L - risk f s M ≤ safe L M f t s d := by
  induction f generalizing t s d with
  | zero =>
    rw [safe]
    split
    · linarith [risk_nonneg 0 d L, risk_nonneg 0 s M]
    · by_cases hd : 2*d+L = 0
      · rw [risk_hit hd]
        linarith [risk_nonneg 0 s M]
      · rw [risk_hit (by omega : 2*s+M = 0)]
        linarith [risk_nonneg 0 d L]
  | succ f ih =>
    rw [safe]
    split
    next hg =>
      rw [hn, le_div_iff₀ (by positivity)]
      have ht : (t:ℝ) * (1-risk f d L-risk f s M) ≤ (t:ℝ)*safe L M f (t-1) s d := by
        by_cases he : t = 0
        · simp [he]
        · exact mul_le_mul_of_nonneg_left (ih _ _ _ (by omega) (by omega) (by omega)) (by positivity)
      have hs : (s:ℝ) * (1-risk f d L-risk f (s-1) M) ≤ (s:ℝ)*safe L M f t (s-1) d := by
        by_cases he : s = 0
        · simp [he]
        · exact mul_le_mul_of_nonneg_left (ih _ _ _ (by omega) (by omega) (by omega)) (by positivity)
      have hd : (d:ℝ) * (1-risk f (d-1) L-risk f s M) ≤ (d:ℝ)*safe L M f t s (d-1) := by
        by_cases he : d = 0
        · simp [he]
        · exact mul_le_mul_of_nonneg_left (ih _ _ _ (by omega) (by omega) (by omega)) (by positivity)
      have r1 := risk_step L (by omega : d ≤ f+1)
      have r2 := risk_step M (by omega : s ≤ f+1)
      rw [show f+1-d = t+s by omega] at r1
      rw [show f+1-s = t+d by omega] at r2
      have hn' : ((t:ℝ)+s+d) = ((f+1:ℕ):ℝ) := by exact_mod_cast hn
      simp only [Nat.cast_add, Nat.cast_one] at r1 r2 hn' ⊢
      linarith
    next hg =>
      by_cases hd : 2*d+L = f+1
      · rw [risk_hit hd]
        linarith [risk_nonneg (f+1) s M]
      · rw [risk_hit (by omega : 2*s+M = f+1)]
        linarith [risk_nonneg (f+1) d L]

theorem suffix_probability {k h : ℕ} (hk : 20 ≤ k) (hh : 1 ≤ h) (hb : 4*h ≤ k) :
    (1/3:ℝ) ≤ safe (k-h-1) (k+h-1) (3*k+h-7) (k-5) k (k+h-2) := by
  have h₁ := initial_risk (n:=3*k+h-7) (b:=k+h-2) (L:=k-h-1) (j:=2)
    (by omega) (by omega) (by omega)
  have h₂ := initial_risk (n:=3*k+h-7) (b:=k) (L:=k+h-1) (j:=6)
    (by omega) (by omega) (by omega)
  apply le_trans _ (safe_lower _ _ _ _ _ _ (by omega) (by omega) (by omega))
  linarith

end
end Leiden
