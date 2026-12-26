module

public import Leiden.PadSlots

@[expose] public section

/-! The graph input has no chosen centers, order record, unit pairing,
entry weight, tail inequality or local escape estimate. Repacking
changes only the auxiliary center field. -/
namespace Leiden.GraphWait
open Finset Real Leiden.CubicCuts Leiden.General Leiden.CubicAssembly
  Leiden.SideDrawing Leiden.BallPacking Leiden.PadSlots Leiden.ActualScan
  Leiden.EntryTree Leiden.RefineTrace
noncomputable section
variable {G : Ring} {d : ℕ}

structure Graph (G : Ring) (d : ℕ) where
  depth : 13 ≤ d
  count : G.cores.card = 2^20
  n : G.n = total d
  links : G.b = (q:ℝ)*units d-1
  draw : ∀ i ∈ G.cores, Drawing G (IndexSet d) i
  ring : ∀ i ∈ G.cores, ∀ X ⊆ G.core i, ∀ Y, G.dst i Y → interaction G.edge X Y ≤ 1
  labels : ∀ i ∈ G.cores, ∀ a ∈ G.left i, a % 2^111 < 2^110 ∧ a + 2^110 ∈ G.right i
  g : Neighborhood
  adj : ∀ x y, Adj G x y ↔ y ∈ g.nbr x
  simple : ∀ x y, G.edge x y = 0 ∨ G.edge x y = 1
  parts : ∀ i ∈ G.cores, ∀ j ∈ G.cores, i ≠ j → Disjoint (G.core i) (G.core j)
  edge : ∀ i, ∀ hi : i ∈ G.cores, ∀ a ∈ (draw i hi).source, Adj G a (G.mate a)

def repack (G : Ring) (P : ℕ → SetV) := {G with pack := P}

def reface {C : Type} [Fintype C] [DecidableEq C] {V M : SetV}
    (s : Face G C V M) (P : ℕ → SetV) : Face (repack G P) C V M :=
  ⟨s.name,s.arcs,s.expansive,s.arms,s.paths,s.spacing,s.cycle⟩

def redraw {C : Type} [Fintype C] [DecidableEq C] {i : ℕ}
    (s : Drawing G C i) (P : ℕ → SetV) : Drawing (repack G P) C i :=
  ⟨s.source,s.target,reface s.left P,reface s.right P,s.disjoint,s.matched,
    s.endpoints,s.images,s.maps,s.inj,s.edges⟩

theorem prepare (s : Graph G d) :
    ∃ P, Nonempty (Blueprint (repack G P) d) ∧ Nonempty (PadSlots.Cubic (repack G P)) := by
  let src := fun i => if h : i ∈ G.cores then (s.draw i h).source else ∅
  choose P sub apart cov using fun i => packing s.g (src i)
  have incl (i) (hi : i ∈ G.cores) : P i ⊆ (s.draw i hi).source := by
    simpa [src,hi] using sub i
  refine ⟨P,⟨⟨s.depth,s.count,s.n,s.links,fun i hi => redraw (s.draw i hi) P,
    incl,?_,s.ring,s.labels⟩⟩,⟨⟨s.g,s.adj,s.simple,s.parts,?_,fun i _ => apart i⟩⟩⟩
  · intro i hi
    refine ⟨fun a => reach s.g a 4,?_,fun a _ => (moore s.g a).2⟩
    change (s.draw i hi).source ⊆ (P i).biUnion _
    change i ∈ G.cores at hi
    simpa [src,hi] using cov i
  · exact fun i hi a ha => s.edge i hi a (incl i hi ha)

/-- The finite-horizon lower bound, including the choice of packing
and the construction of an injective padded shuffle. -/
theorem graph_wait (s : Graph G d) :
    (∃ i ∈ G.cores, ∃ X ⊆ G.core i, 0 < delta G.w (G.core i) ∅ X) ∧
    ∃ P, ∃ b : Blueprint (repack G P) d,
      ∃ pad : Padding (repack G P) ((vertices G).card+1),
      Set.InjOn pad.code (vertices G) ∧
      ∃ t, ∀ {β v : ℝ}, 20 ≤ β →
        Run pad (pairing b) β t (matchCount d) (bitCount d) v →
        exp (13*G.n/10^17) < v := by
  obtain ⟨P,⟨b⟩,⟨g⟩⟩ := prepare s
  obtain ⟨pad,inj⟩ := padded b g
  obtain ⟨miss,t,h⟩ := cubic_wait b
  exact ⟨miss,P,b,pad,inj,t,fun hc run => h hc run⟩

end
end Leiden.GraphWait
