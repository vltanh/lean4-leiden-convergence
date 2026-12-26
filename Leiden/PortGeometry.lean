module

public import Leiden.Layout

@[expose] public section

/-! Geometric certificate at the scale of paths and chunks. The
coarse cut bounds, normalization, spacing charge, parameter margins
and final waiting estimate follow from this certificate. -/
namespace Leiden.PortGeometry
open Finset Real Leiden.CubicCuts Leiden.CubicProcess Leiden.General
noncomputable section

def K : ℝ := 2^20
def ideal (N : ℝ) : ℝ := 3*N/(2*K)
def links (N : ℝ) := (1-1/2^44)*ideal N-1

structure Chunks (y c : ℝ) : Prop where
  counts : ∃ u e : ℝ, y ≤ 128*u+e ∧ e ≤ 128*c ∧ 2*u ≤ c+e
  pos : 0 ≤ c

theorem side {y c : ℝ} (m : Chunks y c) : y/30000 ≤ c := by
  obtain ⟨u,e,h1,h2,h3⟩ := m.counts
  linarith [m.pos]

theorem margin {N : ℝ} (hn : 10^35 ≤ N) :
    200 ≤ links N ∧ links N < ideal N ∧ links N ≤ N ∧
    90000*(ideal N-links N+1) < links N/10000 ∧
    (2*K*N)*4/10^20 ≤ links N := by
  unfold links ideal K
  norm_num
  constructor
  · linarith
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

def smaller (G : Ring) (i : ℕ) (X : SetV) :=
  min (X.card:ℝ) ((G.core i).card-(X.card:ℝ))

/-- The two alternatives record the raw count estimates from
rounding. No gains or transition probabilities occur in them. -/
structure Ports (G : Ring) (N : ℝ) : Prop where
  large : 10^35 ≤ N
  count : (G.cores.card:ℝ) = K
  order : G.n = 2*K*N
  marked : G.b = links N
  sizeL : ∀ i ∈ G.cores, ((G.left i).card:ℝ) = N
  sizeR : ∀ i ∈ G.cores, ((G.right i).card:ℝ) = N
  disjoint : ∀ i ∈ G.cores, Disjoint (G.left i) (G.right i)
  endpoints : ∀ i ∈ G.cores, G.pack i ⊆ G.left i
  targets : ∀ i ∈ G.cores, Set.MapsTo G.mate (G.pack i) (G.right i)
  inj : ∀ i ∈ G.cores, Set.InjOn G.mate (G.pack i)
  packing : ∀ i ∈ G.cores, ∃ balls : ℕ → SetV,
    G.b ≤ ((G.pack i).biUnion balls).card ∧ ∀ a ∈ G.pack i, (balls a).card ≤ 46
  cross : ∀ i ∈ G.cores, border G i (G.left i) = G.b
  ring : ∀ i ∈ G.cores, ∀ X ⊆ G.core i, ∀ Y, G.dst i Y → interaction G.edge X Y ≤ 1
  parallel : ∀ i ∈ G.cores, ∀ X ⊆ G.core i, X ≠ ∅ → X ≠ G.core i →
    aligns G i X → 2 ≤ border G i X ∧ Chunks (smaller G i X) (border G i X)
  transverse : ∀ i ∈ G.cores, ∀ X ⊆ G.core i, ¬aligns G i X →
    ∃ A B, ((A = G.left i ∧ B = G.right i) ∨ (A = G.right i ∧ B = G.left i)) ∧
      ∃ c t : ℝ, Chunks (errors A B X).card c ∧
        2*t ≤ c+(errors A B X).card/240000 ∧ G.b-t+c ≤ border G i X

variable {G : Ring} {N : ℝ}

theorem core_size (p : Ports G N) {i : ℕ} (hi : i ∈ G.cores) :
    ((G.core i).card:ℝ) = 2*N := by
  unfold Ring.core
  rw [card_union_of_disjoint (p.disjoint i hi)]
  push_cast
  rw [p.sizeL i hi,p.sizeR i hi]
  ring

theorem parabola (p : Ports G N) {i : ℕ} (hi : i ∈ G.cores) (X : SetV) :
    nullCut G i X ≤ ideal N := by
  unfold nullCut ideal
  rw [div_le_div_iff₀ G.np (by unfold K; positivity),core_size p hi,p.order]
  unfold K
  nlinarith only [sq_nonneg (N-(X.card:ℝ))]

theorem smallCut (p : Ports G N) {i : ℕ} (hi : i ∈ G.cores) {X : SetV}
    (hx : X ⊆ G.core i) : nullCut G i X ≤ smaller G i X / 60000 := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hx)
  have hn := p.large
  unfold smaller nullCut
  rw [div_le_div_iff₀ G.np (by norm_num),p.order,core_size p hi]
  rw [core_size p hi] at hs
  unfold K
  have x := Nat.cast_nonneg (α:=ℝ) X.card
  have k : 0 ≤ N := by linarith
  rcases le_total (X.card:ℝ) (2*N-X.card) with h|h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg k x]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg k (sub_nonneg.mpr hs),sq_nonneg (2*N-(X.card:ℝ))]

theorem scale (p : Ports G N) : Scale G := by
  have m := margin p.large
  constructor
  · rw [p.marked]; exact m.1
  · rw [p.order,p.marked]; exact m.2.2.2.2
  · rw [p.count,p.order]
    apply le_trans _ (add_one_le_exp _)
    unfold K
    linarith [p.large]

theorem geometry (p : Ports G N) : Geometry G := by
  have m := margin p.large
  refine ⟨?_,?_,p.disjoint,p.endpoints,p.targets,p.inj,?_,p.cross,?_,p.ring,?_,?_,?_,?_⟩
  · apply card_pos.mp
    have h : (0:ℝ) < G.cores.card := by rw [p.count]; unfold K; positivity
    exact_mod_cast h
  · intro i hi
    rw [p.sizeL i hi,p.marked]
    exact m.2.2.1
  · intro i hi
    obtain ⟨balls,hb,h⟩ := p.packing i hi
    have e := (card_biUnion_le (s:=G.pack i) (t:=balls)).trans (sum_le_sum h)
    rw [sum_const,smul_eq_mul] at e
    have e' : (((G.pack i).biUnion balls).card:ℝ) ≤ (G.pack i).card*46 := by exact_mod_cast e
    linarith [Nat.cast_nonneg (α:=ℝ) (G.pack i).card]
  · intro i hi
    unfold nullCut
    rw [core_size p hi,p.sizeL i hi,p.order,p.marked]
    apply lt_of_lt_of_eq m.2.1
    unfold ideal K
    have hp : 0 < N := by linarith [p.large]
    field_simp
    ring
  · intro i hi j hj _
    rw [core_size p hi,core_size p hj,p.order]
    unfold K
    nlinarith [p.large]
  · intro i hi X hx h1 h2 h3
    obtain ⟨hc,counts⟩ := p.parallel i hi X hx h1 h2 h3
    exact ⟨hc,by linarith [smallCut p hi hx,side counts]⟩
  · intro i hi X hx ha
    obtain ⟨A,B,h,c,t,hc,ht,hb⟩ := p.transverse i hi X hx ha
    have he := Leiden.Cubic.mark_charge (Nat.cast_nonneg _) (side hc) (t:=t) (by linarith)
    exact ⟨A,B,h,by linarith⟩
  · intro i hi X _
    rw [p.marked]
    linarith [parabola p hi X, m.2.2.2.1]
end
end Leiden.PortGeometry
