module

public import Leiden.Entry

@[expose] public section

/-! Deterministic verification of the suffix of the first queue.
A visit consumes one of the not-yet-seen vertices. The bounds on the
extra vertices are the inventory constraints of this count description. -/

namespace Leiden
noncomputable section

def Inventory (k h : ℕ) (q : Front) : Prop :=
  q.t+q.ct ≤ k ∧ q.s+q.cs+q.bs ≤ k ∧ q.d+q.bd ≤ k+h

def Seeded (q : Front) : Prop :=
  q.t=5 ∧ q.s=0 ∧ q.d=2 ∧ q.ct+q.cs ≤ 1 ∧ q.bd+q.bs ≤ 1

def Ballot (q : Front) : Prop :=
  q.d+2 ≤ q.t+q.s ∧ q.s+2 ≤ q.t+q.d

theorem barrier_test {k h : ℕ} {q : Front} (hk : 20 ≤ k)
    (hh : 1 ≤ h) (hb : 4*h ≤ k) (hi : Inventory k h q) :
    Ballot q ↔
      (k-q.t)+(k-q.s)+(k+h-q.d) < 2*(k+h-q.d)+(k-h-1) ∧
      (k-q.t)+(k-q.s)+(k+h-q.d) < 2*(k-q.s)+(k+h-1) := by
  unfold Inventory at hi
  unfold Ballot
  omega

theorem pass_invariant {z : ℕ → Front} {n : ℕ} {r : ℝ} (hr : 1 ≤ r)
    (hseed : Seeded (z 0)) (hv : ∀ i < n, Visit (z i) (z (i+1)))
    (hg : ∀ i ≤ n, Ballot (z i)) :
    ∀ i ≤ n, (z i).valid ∧ (z i).forced r ∧ (z i).t+(z i).s+(z i).d = i+7 := by
  intro i hi
  induction i with
  | zero =>
    have h : (z 0).valid := by
      unfold Seeded at hseed
      unfold Front.valid
      omega
    exact ⟨h,queue_scores h hr,by unfold Seeded at hseed; omega⟩
  | succ i ih =>
    obtain ⟨ha,_,he⟩ := ih (by omega)
    obtain ⟨h₁,h₂⟩ := hg _ hi
    have h := preserve_front ha (hv i hi) h₁ h₂
    refine ⟨h,queue_scores h hr,?_⟩
    have hx {a b : Front} (v : Visit a b) :
        b.t+b.s+b.d = a.t+a.s+a.d+1 := by
      cases v <;> dsimp only <;> omega
    rw [hx (hv i hi),he]

theorem singleton_pass {z : ℕ → Front} {n k h : ℕ} {r : ℝ} (hr : 1 ≤ r)
    (hseed : Seeded (z 0)) (hv : ∀ i < n, Visit (z i) (z (i+1)))
    (hg : ∀ i ≤ n, Ballot (z i)) (hi : Inventory k h (z n))
    (hend : n+7 = 3*k+h) :
    (∀ i ≤ n, (z i).forced r) ∧ (z n).t=k ∧ (z n).s=k ∧ (z n).d=k+h ∧
      (z n).ct=0 ∧ (z n).cs=0 ∧ (z n).bd=0 ∧ (z n).bs=0 := by
  have hf := pass_invariant hr hseed hv hg
  refine ⟨fun i him => (hf i him).2.1,?_⟩
  have he := (hf n le_rfl).2.2
  unfold Inventory at hi
  omega

end
end Leiden
