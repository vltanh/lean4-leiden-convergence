module

public import Leiden.SwitchingLaw

@[expose] public section

/-! One bijection of all outgoing to incoming slots. Its admissible
values can have dependent coordinates and global exclusions. -/
namespace Leiden.ChunkExpansion
open Real Finset Leiden.SwitchingLaw
noncomputable section

theorem numerical {x : ℝ} (pos : 0 ≤ x) (small : x ≤ 1/2) (u : ℕ) :
    ((1-x)*(10*x/9)+x)^(32*u) ≤ (x/16)^u * x^(2*u) := by
  let m := (1-x)*(10*x/9)+x
  have one : x ≤ 1 := by linarith
  have a : 0 ≤ m := by unfold m; have := sub_nonneg.mpr one; positivity
  have b : m ≤ 3*x := by unfold m; nlinarith
  have c : m ≤ 4/5 := by unfold m; nlinarith [sq_nonneg (1/2-x)]
  rw [pow_mul, pow_mul x,← mul_pow]
  apply pow_le_pow_left₀ (by exact pow_nonneg a 32)
  change m^32 ≤ _
  rw [show 32 = 3+29 by decide, pow_add]
  apply (mul_le_mul (pow_le_pow_left₀ a b 3) (pow_le_pow_left₀ a c 29)
    (pow_nonneg a _) (by positivity)).trans
  have e : (27:ℝ)*(4/5)^29 ≤ 1/16 := by norm_num
  convert mul_le_mul_of_nonneg_right e (pow_nonneg pos 3) using 1 <;> ring

abbrev Slot (C : Type) := C × Fin 32
variable {C : Type} [Fintype C] [DecidableEq C]
def slots (U : Finset C) := U ×ˢ (univ : Finset (Fin 32))
def fail (P : Finset (Perm (Slot C))) (U : Finset C) :=
  P.filter (fun p => outgoing p (slots U) ≤ 2*U.card)

variable {P : Finset (Perm (Slot C))}

theorem small_cut (h : Rich P) {U : Finset C} {x : ℝ}
    (n : 0 < (Fintype.card C:ℝ)) (pos : 0 < x) (small : x ≤ 1/2)
    (hx : (U.card:ℝ) = x*Fintype.card C) :
    ((fail P U).card:ℝ) ≤ P.card * (x/16)^U.card := by
  have one : x ≤ 1 := by linarith
  have ns : 0 < (Fintype.card (Slot C):ℝ) := by simp only [Slot,Fintype.card_prod,Fintype.card_fin];push_cast; positivity
  have ct : (slots U).card = 32*U.card := by simp [slots,mul_comm]
  have et : ((slots U).card:ℝ) = x*Fintype.card (Slot C) := by
    simp [ct,Slot,hx]; ring
  apply le_of_mul_le_mul_right _ (pow_pos pos (2*U.card))
  calc
    _ = ∑ _p ∈ fail P U, x^(2*U.card) := by simp
    _ ≤ ∑ p ∈ fail P U, x^outgoing p (slots U) := by
      apply sum_le_sum
      intro p hp
      exact pow_le_pow_of_le_one pos.le one (mem_filter.mp hp).2
    _ ≤ ∑ p ∈ P, x^outgoing p (slots U) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ ≤ _ := by
      apply (moment h (slots U) ns pos.le one et).trans
      rw [ct,mul_assoc]
      exact mul_le_mul_of_nonneg_left (numerical pos.le small _) (Nat.cast_nonneg _)

theorem entropy (u : ℕ) {x : ℝ} (hx : (u:ℝ) = x*Fintype.card C) (pos : 0 ≤ x) :
    ((Fintype.card C).choose u:ℝ)*x^u ≤ 4^u := by
  let s := (univ : Finset C)
  have sub : s.powersetCard u ⊆ s.powerset := by
    intro t ht
    exact mem_powerset.mpr (mem_powersetCard.mp ht).1
  have e : exp 1 ≤ 4 := by
    have z : exp (1/2) ≤ 2 := by
      apply (exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)).trans
      norm_num
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
    nlinarith [exp_pos (1/2)]
  calc
    _ = ∑ _t ∈ s.powersetCard u, x^u := by simp [s,card_powersetCard]
    _ = ∑ t ∈ s.powersetCard u, x^t.card := by
      apply sum_congr rfl
      intro t ht
      rw [(mem_powersetCard.mp ht).2]
    _ ≤ ∑ t ∈ s.powerset, x^t.card :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = (x+1)^Fintype.card C := by
      simpa [s] using (prod_add (fun _ : C => x) (fun _ => (1:ℝ)) s).symm
    _ ≤ (exp x)^Fintype.card C := pow_le_pow_left₀ (by positivity) (add_one_le_exp x) _
    _ = (exp 1)^u := by rw [← exp_natCast_mul,← exp_natCast_mul,hx,mul_one,mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le e _

def risk (P : Finset (Perm (Slot C))) (u : ℕ) :=
  if 2*u ≤ Fintype.card C then
    ((univ : Finset C).powersetCard u).biUnion (fail P) else ∅

theorem size_risk (h : Rich P) (u : ℕ) (hu : 0 < u) :
    ((risk P u).card:ℝ) ≤ P.card * (1/4:ℝ)^u := by
  unfold risk
  split
  next le =>
    have hn : 0 < (Fintype.card C:ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card C)
    let x := (u:ℝ)/Fintype.card C
    have hx : (u:ℝ) = x*Fintype.card C := (div_mul_cancel₀ _ hn.ne').symm
    have pos : 0 < x := by unfold x; positivity
    have hs : x ≤ 1/2 := by
      unfold x
      rw [div_le_iff₀ hn]
      linarith [show 2*(u:ℝ) ≤ Fintype.card C by exact_mod_cast le]
    let sets := (univ : Finset C).powersetCard u
    calc
      _ ≤ ∑ U ∈ sets, ((fail P U).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _U ∈ sets, (P.card:ℝ) * (x/16)^u := by
        apply sum_le_sum
        intro U hU
        have e := (mem_powersetCard.mp hU).2
        simpa only [e] using small_cut h (U:=U) hn pos hs (by rw [e,hx])
      _ = P.card * (((Fintype.card C).choose u:ℝ)*x^u) * (1/16:ℝ)^u := by
        simp only [sets,sum_const,nsmul_eq_mul,card_powersetCard,card_univ,div_pow,one_pow]
        ring
      _ ≤ P.card * (4:ℝ)^u * (1/16:ℝ)^u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (entropy u hx pos.le)
          (Nat.cast_nonneg _)) (by positivity)
      _ = _ := by rw [mul_assoc,← mul_pow]; norm_num
  next => simp

def Expands (p : Perm (Slot C)) :=
  ∀ U : Finset C, 2*U.card ≤ Fintype.card C → 2*U.card ≤ outgoing p (slots U)

/-- A single legal assignment works simultaneously for all cuts. -/
theorem simultaneous (h : Rich P) : ∃ p ∈ P, Expands p := by
  let s := Fintype.card C
  let bad := (range s).biUnion (fun i => risk P (i+1))
  have b : (bad.card:ℝ) < P.card := by
    calc
      _ ≤ ∑ i ∈ range s, ((risk P (i+1)).card:ℝ) := by
        unfold bad
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ i ∈ range s, P.card * (1/4:ℝ)^(i+1) :=
        sum_le_sum fun i _ => size_risk h _ (Nat.succ_pos i)
      _ < _ := by
        simp_rw [← mul_sum]
        have z : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr h.nonempty
        apply mul_lt_of_lt_one_right z
        simp_rw [pow_succ,← sum_mul]
        linarith [geom_sum_mul (1/4:ℝ) s,show 0 ≤ (1/4:ℝ)^s by positivity]
  have ns : ¬P ⊆ bad := by
    intro sub
    exact b.not_ge (by exact_mod_cast card_le_card sub)
  obtain ⟨p,hp,ok⟩ := not_subset.mp ns
  refine ⟨p,hp,?_⟩
  intro U hu
  by_contra! lt
  have z : 0 < U.card := by omega
  have hz : U.card-1 ∈ range s := by unfold s; rw [mem_range]; omega
  apply ok
  apply mem_biUnion.mpr
  refine ⟨U.card-1,hz,?_⟩
  rw [Nat.sub_add_cancel z,risk,ite_eq_left hu]
  exact mem_biUnion.mpr ⟨U,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,mem_filter.mpr ⟨hp,lt.le⟩⟩

end
end Leiden.ChunkExpansion
