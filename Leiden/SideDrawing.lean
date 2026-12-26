module

public import Leiden.MarkPaths

@[expose] public section

/-! Format for attaching the constructed side graphs to vertex labels
and combining the cuts. Each of the two edge counts may independently
use the side budget, since the two estimates are never added. -/
namespace Leiden.SideDrawing
open Finset Leiden.CubicCuts Leiden.PortGeometry Leiden.General Leiden.SideCuts
  Leiden.ChunkExpansion Leiden.SwitchingLaw Leiden.MarkPaths
noncomputable section
variable {C : Type} [Fintype C] [DecidableEq C] {G : Ring} {V M X : SetV}

def paint (name : Vertex C ≃ ↥V) (X : SetV) (v : Vertex C) :=
  decide ((name v).val ∈ X)

omit [DecidableEq C] in
theorem counting (name : Vertex C ≃ ↥V) (X : SetV) (b : Bool) :
    (shore (paint name X) b).card = (if b then V ∩ X else V \ X).card := by
  apply card_bij (fun v _ => (name v).val)
  · intro v hv
    cases b <;> simpa [shore,paint,(name v).property] using hv
  · intro v _ w _ h
    exact name.injective (Subtype.ext h)
  · intro x hx
    have hv : x ∈ V := by cases b <;> simp at hx <;> exact hx.1
    refine ⟨name.symm ⟨x,hv⟩,?_,by simp⟩
    cases b <;> simp [shore,paint,hv] at hx ⊢ <;> exact hx

def cost (G : Ring) (V X : SetV) := interaction G.edge (V ∩ X) (V \ X)
def low (V X : SetV) := min (V ∩ X).card (V \ X).card

structure Face (G : Ring) (C : Type) [Fintype C] [DecidableEq C] (V M : SetV) where
  name : Vertex C ≃ ↥V
  arcs : Perm (Slot C)
  expansive : Expands arcs
  arms : Arms V M 240000
  paths : ∀ X, (boundary arcs (paint name X):ℝ) ≤ cost G V X
  spacing : ∀ X, ((cuts M 240000 arms.path X).card:ℝ) ≤ cost G V X
  cycle : ∀ X, 0 < low V X → 2 ≤ cost G V X

theorem rounded (s : Face G C V M) (X : SetV) :
    Chunks (low V X) (cost G V X) := by
  apply chunks _ s.expansive _ (s.paths X)
  intro b
  rw [counting]
  cases b <;> simp [low]

theorem combine {y u v c d z : ℝ} (a : Chunks u c) (b : Chunks v d)
    (small : y ≤ u+v) (big : c+d ≤ z) : Chunks y z := by
  obtain ⟨x,e,h1,h2,h3⟩ := a.counts
  obtain ⟨w,f,k1,k2,k3⟩ := b.counts
  refine ⟨⟨x+w,e+f,by linarith,by linarith,by linarith⟩,by linarith [a.pos,b.pos]⟩

def crossing (M : SetV) (f : ℕ → ℕ) (X : SetV) :=
  M.filter (fun a => ¬(a ∈ X ↔ f a ∈ X))

structure Drawing (G : Ring) (C : Type) [Fintype C] [DecidableEq C] (i : ℕ) where
  source : SetV
  target : SetV
  left : Face G C (G.left i) source
  right : Face G C (G.right i) target
  disjoint : Disjoint (G.left i) (G.right i)
  matched : (source.card:ℝ) = G.b
  endpoints : source ⊆ G.left i
  images : target ⊆ G.right i
  maps : Set.MapsTo G.mate source target
  inj : Set.InjOn G.mate source
  edges : ∀ X ⊆ G.core i, border G i X =
    cost G (G.left i) X + cost G (G.right i) X + (crossing source G.mate X).card

variable {i : ℕ} (d : Drawing G C i)

theorem whole (d : Drawing G C i) : border G i (G.left i) = G.b := by
  have e : crossing d.source G.mate (G.left i) = d.source := by
    apply filter_true_of_mem
    intro x hx
    exact fun h => disjoint_left.mp d.disjoint (h.mp (d.endpoints hx)) (d.images (d.maps hx))
  rw [d.edges _ subset_union_left,e,d.matched]
  simp [cost,interaction,disjoint_iff_inter_eq_empty.mp d.disjoint.symm]

theorem escaping (d : Drawing G C i) {D E X : SetV}
    (he : ∀ a ∈ d.source, a ∉ D → G.mate a ∉ E → ¬(a ∈ X ↔ G.mate a ∈ X)) :
    d.source.card ≤ (crossing d.source G.mate X).card + (D ∩ d.source).card +
      (E ∩ d.target).card := by
  let bad := d.source.filter (fun a => G.mate a ∈ E)
  have h : bad.card ≤ (E ∩ d.target).card := by
    apply card_le_card_of_injOn G.mate _ (d.inj.mono (filter_subset _ _))
    intro a ha
    exact mem_inter.mpr ⟨(mem_filter.mp ha).2,d.maps (mem_filter.mp ha).1⟩
  have sub : d.source ⊆ crossing d.source G.mate X ∪ (D ∩ d.source) ∪ bad := by
    intro a ha
    by_cases hm : G.mate a ∈ E
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,hm⟩)
    apply mem_union_left
    by_cases hd : a ∈ D
    · exact mem_union_right _ (mem_inter.mpr ⟨hd,ha⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨ha,he a ha hd hm⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) h))


theorem parallel (d : Drawing G C i) (hx : X ⊆ G.core i) (ne : X ≠ ∅)
    (proper : X ≠ G.core i) (ha : aligns G i X) :
    2 ≤ border G i X ∧ Chunks (smaller G i X) (border G i X) := by
  have eq : low (G.left i) X + low (G.right i) X = X.card ∨
      low (G.left i) X + low (G.right i) X = (G.core i \ X).card := by
    unfold low
    rcases ha with ⟨a,b⟩|⟨a,b⟩
    · left
      rw [min_eq_left a,min_eq_left b,← card_union_of_disjoint
        (d.disjoint.mono inter_subset_left inter_subset_left),← union_inter_distrib_right]
      exact congrArg Finset.card (inter_eq_right.mpr hx)
    · right
      rw [min_eq_right a,min_eq_right b,← card_union_of_disjoint
        (d.disjoint.mono sdiff_subset sdiff_subset),← union_sdiff_distrib]
      rfl
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hx,proper⟩)
  have pos : 0 < low (G.left i) X + low (G.right i) X := by
    rcases eq with h|h
    · rw [h]; exact card_pos.mpr (ne_empty_iff_nonempty.mp ne)
    · rw [h,card_sdiff_of_subset hx];omega
  have le : smaller G i X ≤ (low (G.left i) X:ℝ) + low (G.right i) X := by
    unfold smaller
    rw [← Nat.cast_add]
    rcases eq with h|h
    · rw [h]; exact min_le_left _ _
    · rw [h,card_sdiff_of_subset hx,Nat.cast_sub lt.le]; exact min_le_right _ _
  have e : cost G (G.left i) X + cost G (G.right i) X ≤ border G i X := by
    rw [d.edges X hx]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have left := rounded d.left X
  have right := rounded d.right X
  refine ⟨?_,combine left right le e⟩
  by_cases h : 0 < low (G.left i) X
  · linarith [d.left.cycle X h,right.pos]
  · linarith [d.right.cycle X (by omega),left.pos]

def Opposite (G : Ring) (i : ℕ) (X : SetV) :=
  ∃ A B, ((A = G.left i ∧ B = G.right i) ∨ (A = G.right i ∧ B = G.left i)) ∧
    ∃ c t : ℝ, Chunks (errors A B X).card c ∧
      2*t ≤ c+(errors A B X).card/240000 ∧ G.b-t+c ≤ border G i X

theorem deviations (d : Drawing G C i) {A B D E : SetV} (hx : X ⊆ G.core i)
    (dir : (A = G.left i ∧ B = G.right i) ∨ (A = G.right i ∧ B = G.left i))
    (left : D = G.left i ∩ X ∨ D = G.left i \ X)
    (right : E = G.right i ∩ X ∨ E = G.right i \ X)
    (size : (errors A B X).card = D.card + E.card)
    (hl : D.card = low (G.left i) X) (hr : E.card = low (G.right i) X)
    (he : ∀ a ∈ d.source, a ∉ D → G.mate a ∉ E → ¬(a ∈ X ↔ G.mate a ∈ X)) :
    Opposite G i X := by
  have ls := spacing d.left.arms left (d.left.spacing X)
  have rs := spacing d.right.arms right (d.right.spacing X)
  have k : (d.source.card:ℝ) ≤ (crossing d.source G.mate X).card +
      ((D ∩ d.source).card:ℝ)+(E ∩ d.target).card := by exact_mod_cast escaping d he
  rw [d.matched] at k
  refine ⟨A,B,dir,cost G (G.left i) X + cost G (G.right i) X,
    ((D ∩ d.source).card:ℝ) + (E ∩ d.target).card,?_,?_,?_⟩
  · apply combine (rounded d.left X) (rounded d.right X) _ le_rfl
    rw [size,hl,hr,Nat.cast_add]
  · rw [size,Nat.cast_add];linarith
  · rw [d.edges X hx];linarith

theorem transverse (d : Drawing G C i) (hx : X ⊆ G.core i) (ha : ¬aligns G i X) :
    Opposite G i X := by
  unfold aligns at ha
  by_cases h : (G.left i ∩ X).card ≤ (G.left i \ X).card
  · have j : (G.right i \ X).card ≤ (G.right i ∩ X).card := by omega
    refine deviations d (D:=G.left i ∩ X) (E:=G.right i \ X) hx
      (.inr ⟨rfl,rfl⟩) (.inl rfl) (.inr rfl) ?_ (min_eq_left h).symm (min_eq_right j).symm ?_
    · unfold errors
      rw [card_union_of_disjoint (d.disjoint.symm.mono sdiff_subset inter_subset_left),add_comm]
    · intro a ha nd ne eq
      apply ne
      exact mem_sdiff.mpr ⟨d.images (d.maps ha),fun hm =>
        nd (mem_inter.mpr ⟨d.endpoints ha,eq.mpr hm⟩)⟩
  · have j : (G.right i ∩ X).card ≤ (G.right i \ X).card := by omega
    refine deviations d (D:=G.left i \ X) (E:=G.right i ∩ X) hx
      (.inl ⟨rfl,rfl⟩) (.inr rfl) (.inl rfl) ?_ (min_eq_right (by omega)).symm
      (min_eq_left j).symm ?_
    · exact card_union_of_disjoint (d.disjoint.mono sdiff_subset inter_subset_left)
    · intro a ha nd ne eq
      apply nd
      exact mem_sdiff.mpr ⟨d.endpoints ha,fun hm =>
        ne (mem_inter.mpr ⟨d.images (d.maps ha),eq.mp hm⟩)⟩

end
end Leiden.SideDrawing
