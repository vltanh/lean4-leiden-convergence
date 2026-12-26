module

public import Leiden.EntryTree
public import Leiden.SideDrawing

@[expose] public section

/-! A complete binary heap avoids partial last layers. Its height
determines every parameter, including the exact draw budgets. -/
namespace Leiden.CubicAssembly
open Finset Real Leiden.CubicCuts Leiden.PortGeometry Leiden.CubicProcess
  Leiden.ActualScan Leiden.EntryTree Leiden.SideDrawing Leiden.SideFamily
  Leiden.SideCuts Leiden.General
noncomputable section

def cells (d : ℕ) := 2^d-1
def units (d : ℕ) := 2^104*cells d
def total (d : ℕ) := 2^111*(2^20*units d)
def matchCount (d : ℕ) := ∑ j ∈ range 111, total d / 2^(j+1)
def tier (d j : ℕ) := 2^20*2^104*2^(d-1-j)
def bitCount (d : ℕ) := ∑ j ∈ range d, tier d j*(j+1)
def sideSize (d : ℕ) : ℝ := (2:ℝ)^110*units d
def q : ℕ := 3*(2^89-2^45)
abbrev IndexSet (d : ℕ) := Ch (Fin (units d))

theorem sizes {d : ℕ} (depth : 13 ≤ d) :
    70*2^110 ≤ units d ∧ 10^35 ≤ sideSize d ∧ 384*(2:ℝ)^220 ≤ total d := by
  have h : 2^13 ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide) depth
  have a : 70*2^110 ≤ units d := by unfold units cells;omega
  have b : (70:ℝ)*2^110 ≤ units d := by exact_mod_cast a
  refine ⟨a,?_,?_⟩
  · unfold sideSize;linarith
  · unfold total;push_cast;linarith

theorem expanding {d : ℕ} (depth : 13 ≤ d)
    (pre : Prior (Fin (units d)) (2*2^110)) :
    ∃ p q, Suitable pre.F p ∧ Suitable pre.F q ∧
      ∀ i j, ¬PortPlacement.Same (unitOf i) (unitOf (p i)) (unitOf j) (unitOf (q j)) :=
  two_sides pre (by rw [Fintype.card_fin]; exact (sizes depth).1)

theorem match_budget (d : ℕ) : (matchCount d:ℝ) ≤ total d := by
  simpa only [matchCount,Nat.cast_sum] using Layout.contraction_budget (total d) 111

theorem tier_bound (d j : ℕ) (h : j ∈ range d) :
    (tier d j:ℝ) ≤ ((total d:ℝ)/2^111)/2^j := by
  have hj := mem_range.mp h
  have a : (2:ℕ)^(d-1) ≤ cells d := by
    have x : 1 ≤ (2:ℕ)^(d-1) := Nat.one_le_pow _ _ (by decide)
    unfold cells
    conv_rhs => rw [show d = d-1+1 by omega,pow_succ]
    omega
  have b : tier d j * 2^j ≤ 2^20 * units d := by
    unfold tier units
    rw [mul_assoc,← pow_add 2 (d-1-j) j,show d-1-j+j = d-1 by omega,← mul_assoc]
    exact Nat.mul_le_mul_left _ a
  have e : (tier d j:ℝ) * 2^j ≤ 2^20 * (units d:ℝ) := by exact_mod_cast b
  rw [le_div_iff₀ (by positivity)]
  unfold total
  push_cast
  linarith

theorem bit_budget (d : ℕ) (hp : 0 < (total d:ℝ)) :
    (bitCount d:ℝ) ≤ total d/10^29 := by
  simpa [bitCount] using Layout.heap_budget hp d (fun j => (tier d j:ℝ)) (tier_bound d)

variable {G : Ring} {d : ℕ} {m : ℕ}
structure Blueprint (G : Ring) (d : ℕ) where
  depth : 13 ≤ d
  count : G.cores.card = 2^20
  n : G.n = total d
  links : G.b = (q:ℝ)*units d-1
  draw : ∀ i ∈ G.cores, Drawing G (IndexSet d) i
  retained : ∀ i, ∀ hi : i ∈ G.cores, G.pack i ⊆ (draw i hi).source
  cover : ∀ i, ∀ hi : i ∈ G.cores, ∃ balls : ℕ → SetV,
    (draw i hi).source ⊆ (G.pack i).biUnion balls ∧ ∀ a ∈ G.pack i, (balls a).card ≤ 46
  ring : ∀ i ∈ G.cores, ∀ X ⊆ G.core i, ∀ Y, G.dst i Y → interaction G.edge X Y ≤ 1
  labels : ∀ i ∈ G.cores, ∀ a ∈ G.left i, a % 2^111 < 2^110 ∧ a + 2^110 ∈ G.right i

theorem count_side {V M : SetV} (s : Face G (IndexSet d) V M) : (V.card:ℝ) = sideSize d := by
  have e := Fintype.card_congr s.name
  simp only [Vertex,IndexSet,Ch,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at e
  rw [← e]
  unfold sideSize
  push_cast; ring

def pairing (b : Blueprint G d) : Units G where
  unit x := x/2^111
  twin x := x+2^110
  targets := fun i hi x hx => (b.labels i hi x hx).2
  inj := fun _ _ _ _ _ _ e => Nat.add_right_cancel e
  same := by
    intro i hi a ha
    have e := (b.labels i hi a ha).1
    dsimp
    omega

theorem ports (b : Blueprint G d) : Ports G (sideSize d) := by
  refine ⟨(sizes b.depth).2.1,?_,?_,?_,fun i hi => count_side (b.draw i hi).left,
    fun i hi => count_side (b.draw i hi).right,fun i hi => (b.draw i hi).disjoint,
    fun i hi => (b.retained i hi).trans (b.draw i hi).endpoints,
    fun i hi _ hx => (b.draw i hi).images ((b.draw i hi).maps (b.retained i hi hx)),
    fun i hi => (b.draw i hi).inj.mono (b.retained i hi),?_,
    fun i hi => whole (b.draw i hi),b.ring,
    fun i hi _ hx => parallel (b.draw i hi) hx,
    fun i hi _ hx => transverse (b.draw i hi) hx⟩
  · rw [b.count];norm_num [K]
  · rw [b.n];unfold total sideSize K;push_cast;ring
  · rw [b.links];unfold q links ideal K sideSize;norm_num;ring
  · intro i hi
    obtain ⟨balls,h1,h2⟩ := b.cover i hi
    refine ⟨balls,?_,h2⟩
    rw [← (b.draw i hi).matched]
    exact_mod_cast card_le_card h1

theorem cubic_wait (b : Blueprint G d) :
    (∃ i ∈ G.cores, ∃ X ⊆ G.core i, 0 < delta G.w (G.core i) ∅ X) ∧
    ∃ t, ∀ {m} {pad : Padding G m} {β v : ℝ}, 20 ≤ β →
      Run pad (pairing b) β t (matchCount d) (bitCount d) v → exp (13*G.n/10^17) < v := by
  have large := (sizes b.depth).2.2
  rw [← b.n] at large
  obtain ⟨miss,t,h⟩ := shuffled_cubic (ports b) large
  refine ⟨miss,t,?_⟩
  intro m pad β v cold run
  have hn := G.np
  rw [b.n] at hn
  exact h cold (by rw [b.n];exact match_budget d) (by rw [b.n];exact bit_budget d hn) run

end
end Leiden.CubicAssembly
