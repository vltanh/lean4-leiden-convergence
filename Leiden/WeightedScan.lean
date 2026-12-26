module

public import Leiden.GraphWait

@[expose] public section

/-! Compute the first interval directly from all eligible target
blocks. The remaining intervals may be arranged adversarially. -/
namespace Leiden.WeightedScan
open Finset Real Leiden.General Leiden.CubicCuts Leiden.RefineTrace Leiden.ActualScan
  Leiden.PortGeometry Leiden.Layout
noncomputable section
open scoped Classical
variable {G : Ring} {N : ℝ} {m i a : ℕ} {r : Input G m} {p : Labels}

def blockOf (G : Ring) (i : ℕ) (p : Labels) (y : ℕ) :=
  (G.core i).filter (fun x => p x = y)

def eligible (G : Ring) (i : ℕ) (B : SetV) :=
  0 ≤ interaction G.w B (G.core i \ B)

def candidates (G : Ring) (i : ℕ) (p : Labels) (a : ℕ) :=
  ((G.core i).image p).filter (fun y =>
    y ≠ p a ∧ eligible G i (blockOf G i p y) ∧
    0 ≤ interaction G.w {a} (blockOf G i p y))

def weight (G : Ring) (i : ℕ) (p : Labels) (a : ℕ) (β : ℝ) (y : ℕ) :=
  exp (β*interaction G.w {a} (blockOf G i p y))

def total (G : Ring) (i : ℕ) (p : Labels) (a : ℕ) (β : ℝ) :=
  1+∑ y ∈ candidates G i p a, weight G i p a β y

theorem has_member {y : ℕ} (hy : y ∈ candidates G i p a) :
    (blockOf G i p y).Nonempty := by
  obtain ⟨x,hx,he⟩ := mem_image.mp (mem_filter.mp hy).1
  exact ⟨x,mem_filter.mpr ⟨hx,he⟩⟩

theorem single {x : ℕ} (h : Free p x) (hx : x ∈ G.core i) :
    blockOf G i p x = {x} := by
  ext z
  simp only [blockOf,mem_filter,mem_singleton,h z]
  exact and_iff_right_of_imp (by rintro rfl; exact hx)

theorem positive (geo : Ports G N) (pad : Padding G m) (hi : i ∈ G.cores)
    {x y : ℕ} {B : SetV} (h : B ⊆ G.core i) (hy : y ∈ B) (edge : Adj G x y) :
    0 ≤ interaction G.w {x} B := by
  have he : 1 ≤ interaction G.edge {x} B := by
    simp only [interaction,sum_singleton]
    rw [← show G.edge x y = 1 from edge]
    apply single_le_sum _ hy
    intro j _
    rcases pad.simple x j with h|h <;> simp [h]
  have hs : (B.card:ℝ) ≤ 2*N := (Nat.cast_le.mpr (card_le_card h)).trans_eq (core_size geo hi)
  rw [pair_score,card_singleton,Nat.cast_one,mul_one,sub_nonneg]
  apply le_trans _ he
  rw [div_le_iff₀ G.np,geo.order]
  unfold K
  linarith [geo.large]

theorem parameters (geo : Ports G N) (pad : Padding G m) (graph : PadSlots.Cubic G)
    (hi : i ∈ G.cores)
    (ha : a ∈ G.pack i) (free : ∀ z, Near G a z → Free p z) :
    (Free p a ∧ eligible G i {a}) ∧ p (G.mate a) ∈ candidates G i p a := by
  have g := geometry geo
  have h1 := g.endpoints i hi ha
  have h2 := g.targets i hi ha
  have x : a ∈ G.core i := mem_union_left _ h1
  have y : G.mate a ∈ G.core i := mem_union_right _ h2
  have ne : G.mate a ≠ a := fun e => disjoint_left.mp (g.disjoint i hi) h1 (e ▸ h2)
  have adj := pad.edge i hi a ha
  have rev : Adj G (G.mate a) a :=
    (graph.adj _ _).mpr (graph.g.symmetric _ _ ((graph.adj _ _).mp adj))
  have fa := free a (.inl rfl)
  have fb := free _ (.inr adj)
  refine ⟨⟨fa,positive geo pad hi sdiff_subset (mem_sdiff.mpr
    ⟨y,by simpa using ne⟩) adj⟩,mem_filter.mpr ⟨mem_image_of_mem _ y,?_⟩⟩
  rw [(fb _).mpr rfl,(fa _).mpr rfl,single fb y]
  exact ⟨ne,positive geo pad hi sdiff_subset (mem_sdiff.mpr
    ⟨x,by simpa using ne.symm⟩) rev,
    positive geo pad hi (singleton_subset_iff.mpr y) (mem_singleton_self _) adj⟩

theorem single_weight (pad : Padding G m) (free : ∀ z, Near G a z → Free p z)
    {y : ℕ} (hy : y ∈ candidates G i p a) (β : ℝ) :
    Adj G a y ∧ weight G i p a β y = exp (β*(1-3/G.n)) := by
  obtain ⟨x,hx,he⟩ := neighbor pad (has_member hy) (mem_filter.mp hy).2.2.2
  have f := free _ (.inr he)
  obtain ⟨hi,eq⟩ := mem_filter.mp hx
  have e : y = x := eq.symm.trans ((f _).mpr rfl)
  rw [e]
  refine ⟨he,?_⟩
  rw [weight,single f hi,pair_score]
  simp [interaction,show G.edge a x = 1 from he]

theorem interval (geo : Ports G N) (pad : Padding G m) (graph : PadSlots.Cubic G)
    (hi : i ∈ G.cores) (ha : a ∈ G.pack i)
    (free : ∀ z, Near G a z → Free p z) (β : ℝ) :
    let w := exp (β*(1-3/G.n))
    w/(1+3*w) ≤ weight G i p a β (p (G.mate a))/total G i p a β := by
  let w := exp (β*(1-3/G.n))
  have all (y) (hy : y ∈ candidates G i p a) := single_weight pad free hy β
  have sub : candidates G i p a ⊆ graph.g.nbr a :=
    fun y hy => (graph.adj _ _).mp (all y hy).1
  have h : ((candidates G i p a).card:ℝ) ≤ 3 := by
    exact_mod_cast (card_le_card sub).trans (graph.g.degree a)
  have bound : total G i p a β = 1+(candidates G i p a).card*w := by
    unfold total
    rw [sum_congr rfl (fun y hy => (all y hy).2),sum_const,nsmul_eq_mul]
  have wp : 0 < w := exp_pos _
  have e := (parameters geo pad graph hi ha free).2
  dsimp only
  rw [(all _ e).2,bound]
  exact div_le_div_of_nonneg_left wp.le (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h wp.le))


/-- A sampled interval can be split off exactly at its normalized
weight. Outside the first interval permit any remaining outcome,
even staying. -/
def available (G : Ring) (i : ℕ) (p : Labels) (a : ℕ) :=
  Free p a ∧ eligible G i {a}

def select (s : Sample G r) (i : ℕ) (p : Labels) (a : ℕ) (other : Option ℕ) :=
  let y := p (G.mate a)
  if available G i p a then
    if a ∈ G.pack i ∧ y ∈ candidates G i p a ∧
        s.u a < weight G i p a s.β y / total G i p a s.β then some y else other
  else none

def update (a : ℕ) (p : Labels) : Option ℕ → Labels
  | none => p
  | some y => Function.update p a y

theorem as_merge {s : Sample G r} {other : Option ℕ}
    (legal : ∀ y, other = some y → y ∈ candidates G i p a) :
    Merge G a p (update a p (select s i p a other)) := by
  have ok (h : available G i p a) (y) (hy : y ∈ candidates G i p a) :
      Merge G a p (update a p (some y)) :=
    .join _ (has_member hy) y (fun _ hx => (mem_filter.mp hx).2) h.1 (mem_filter.mp hy).2.2.2
  simp only [select]
  split
  next av =>
    split
    next h => exact ok av _ h.2.1
    next =>
      cases other with
      | none => exact .stay
      | some y => exact ok av y (legal y rfl)
  next => exact .stay

inductive Weighted (s : Sample G r) (i : ℕ) : Labels → List ℕ → Labels → Prop where
  | nil (p : Labels) : Weighted s i p [] p
  | cons {a : ℕ} {p : Labels} {xs : List ℕ} {out : Labels} (other : Option ℕ)
      (legal : ∀ y, other = some y → y ∈ candidates G i p a)
      (more : Weighted s i (update a p (select s i p a other)) xs out) :
      Weighted s i p (a::xs) out

theorem weighted_pass (geo : Ports G N) (pad : Padding G m) (graph : PadSlots.Cubic G)
    (hi : i ∈ G.cores) {s : Sample G r} {xs : List ℕ} {out : Labels}
    (h : Weighted s i p xs out) : Pass s i p xs out := by
  induction h with
  | nil => exact .endScan _
  | @cons a p xs out other legal _ ih =>
    refine .step (as_merge legal) ?_ ih
    intro ha free w hlt
    obtain ⟨av,can⟩ := parameters geo pad graph hi ha free
    have e := lt_of_lt_of_le hlt (interval geo pad graph hi ha free s.β)
    have avi : available G i p a := av
    simp [select,avi,ha,can,e,update]

end
end Leiden.WeightedScan
