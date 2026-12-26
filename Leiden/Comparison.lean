module

public import Leiden.WeightedScan

@[expose] public section

/-! A specific lower comparison, with no execution-tree premise.
Count a draw as an immediate escape whenever *some* weighted scan
and some hierarchy can make a positive move. This deliberately
allows the adversary to know the whole draw. -/
namespace Leiden.Comparison
open Finset Real Leiden.CubicCuts Leiden.General Leiden.CubicAssembly Leiden.GraphWait
  Leiden.ActualScan Leiden.Shuffle Leiden.ShuffledWait Leiden.EntryTree
  Leiden.RefineTrace Leiden.WeightedScan Leiden.PortGeometry Leiden.CubicProcess
noncomputable section
open scoped Classical

variable {G : Ring} {d m t a b : ℕ} {pad : Padding G m} {β v : ℝ} {U : Units G}

def possible (pad : Padding G m) (r : Input G m) :=
  ∃ i ∈ G.cores, ∃ s : Sample G r, ∃ order : List ℕ,
    (∀ x, x ∈ order ↔ x ∈ G.core i) ∧
    order.Pairwise (fun x y => pos r (pad.code x) < pos r (pad.code y)) ∧
    ∃ out, Weighted s i id order out ∧
    ∃ layers : List Labels, ∃ label Y, G.dst i Y ∧
      0 < delta G.w (G.core i) Y
        ((G.core i).filter (fun a => higher out layers a = label))

def stop (pad : Padding G m) (r : Input G m) : Bool := decide (possible pad r)

theorem witness (blue : Blueprint G d) (graph : PadSlots.Cubic G) (r : Input G m)
    (h : stop pad r = true) : Exit pad r := by
  obtain ⟨i,hi,s,xs,all,sorted,out,steps,L,label,Y,hy,gain⟩ :=
    of_decide_eq_true (show decide (possible pad r) = true from h)
  exact .higherLevel hi ⟨s,xs,all,sorted,out,weighted_pass (ports blue) pad graph hi steps⟩
    L label hy gain

def risk (pad : Padding G m) := avg (fun r => if stop pad r then 1 else 0)

def truncated (pad : Padding G m) (t : ℕ) :=
  ∑ j ∈ range (t+1), (1-risk pad)^j

theorem attempts (blue : Blueprint G d) (graph : PadSlots.Cubic G) (t : ℕ) :
    Stage pad t (truncated pad t) := by
  induction t with
  | zero => simpa [truncated] using (Stage.terminal (pad:=pad))
  | succ t ih =>
    have e : truncated pad (t+1) = 1+avg (fun r => if stop pad r then 0 else truncated pad t) := by
      have hz : 0 < (Fintype.card (Input G m):ℝ) := by exact_mod_cast Fintype.card_pos
      have z (r) : (if stop pad r then 0 else truncated pad t) =
          (1-(if stop pad r then 1 else 0))*truncated pad t := by split <;> ring
      have recu : truncated pad (t+1) = 1+(1-risk pad)*truncated pad t := by
        unfold truncated
        rw [sum_range_succ',pow_zero,add_comm,mul_sum]
        simp_rw [pow_succ']
      rw [recu,risk,avg,avg]
      simp_rw [z]
      rw [← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
      field_simp
    rw [e]
    exact .visit (stop pad) (fun _ => truncated pad t) (witness blue graph) (fun _ _ => ih)

theorem coins (h : Stage pad t v) (b : ℕ) :
    Run pad U β t 0 b ((1/2:ℝ)^b*v) := by
  induction b with
  | zero => rw [pow_zero,one_mul];exact .ready h
  | succ b ih =>
    convert Run.bit ih (show (0:ℝ) ≤ 0 from le_rfl) using 1
    rw [pow_succ];ring

theorem pairs (h : Run pad U β t a b v) {j : ℕ} (hj : j ≤ 110) (k : ℕ) :
    Run pad U β t (a+k) b (Dyadic.cost (Layout.pen G j) β ^ k * v) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    convert Run.pair j hj ih ih (show (0:ℝ) ≤ 0 from le_rfl) using 1
    rw [pow_succ]
    unfold Dyadic.cost stay
    ring

def contraction (G : Ring) (β : ℝ) (d j : ℕ) :=
  Dyadic.cost (Layout.pen G j) β ^ (total d / 2^(j+1))

theorem levels (h : Run pad U β t 0 b v) (d k : ℕ) (hk : k ≤ 111) :
    Run pad U β t (∑ j ∈ range k, total d / 2^(j+1)) b
      ((∏ j ∈ range k, contraction G β d j)*v) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [sum_range_succ,prod_range_succ,mul_comm _ (contraction G β d k),mul_assoc]
    exact pairs (ih (by omega)) (by omega : k ≤ 110) _

def comparison (pad : Padding G m) (d t : ℕ) (β : ℝ) :=
  (∏ j ∈ range 111, contraction G β d j)*((1/2:ℝ)^bitCount d*truncated pad t)

/-- The charged comparison is a member of the admissible class
and has an explicit value for each finite horizon. -/
theorem realized (blue : Blueprint G d) (graph : PadSlots.Cubic G) (t : ℕ) (β : ℝ) :
    Run pad (pairing blue) β t (matchCount d) (bitCount d) (comparison pad d t β) :=
  levels (coins (attempts blue graph t) (bitCount d)) d 111 le_rfl

theorem explicit_wait (s : Graph G d) :
    (∃ i ∈ G.cores, ∃ X ⊆ G.core i, 0 < delta G.w (G.core i) ∅ X) ∧
    ∃ P, ∃ pad : Padding (repack G P) ((PadSlots.vertices G).card+1),
      Set.InjOn pad.code (PadSlots.vertices G) ∧
      risk pad ≤ exp (-(153*G.n/10^18)) ∧
      ∃ t, ∀ β : ℝ, 20 ≤ β → exp (13*G.n/10^17) < comparison pad d t β := by
  obtain ⟨P,⟨blue⟩,⟨graph⟩⟩ := prepare s
  obtain ⟨pad,inj⟩ := PadSlots.padded blue graph
  obtain ⟨miss,t,h⟩ := cubic_wait blue
  exact ⟨miss,P,pad,inj,escape (ports blue) (stop pad) (witness blue graph),
    t,fun β hc => h hc (realized blue graph t β)⟩

end
end Leiden.Comparison
