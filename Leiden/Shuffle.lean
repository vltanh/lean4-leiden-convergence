module

public import Leiden.SwitchingLaw

@[expose] public section

/-! The rank/quarter experiment derived from a *single* uniformly
shuffled padded population. There is no independence premise on the
relative order of individual balls. -/
namespace Leiden.Shuffle
open Finset Leiden.CubicCuts Leiden.Tickets
noncomputable section
variable {U : SetV} {m : ℕ}

abbrev Pop (U : SetV) (m : ℕ) := (↥U × Fin 10) ⊕ Fin m
abbrev Raw (U : SetV) (m : ℕ) := Equiv.Perm (Pop U m) × (↥U → Fin 4)

def pos (r : Raw U m) (a : Pop U m) := ((Fintype.equivFin (Pop U m)) (r.1 a)).val
theorem pos_inj (r : Raw U m) : Function.Injective (pos r) :=
  fun _ _ e => r.1.injective ((Fintype.equivFin _).injective (Fin.ext e))

def earliest (r : Raw U m) (a : ↥U) :=
  (exists_min_image (univ : Finset (Fin 10)) (fun j => pos r (.inl (a,j))) univ_nonempty).choose

theorem first (r : Raw U m) (a : ↥U) (j : Fin 10) :
    pos r (.inl (a,earliest r a)) ≤ pos r (.inl (a,j)) :=
  (exists_min_image (univ : Finset (Fin 10)) (fun i => pos r (.inl (a,i)))
    univ_nonempty).choose_spec.2 j (mem_univ _)

def draw (r : Raw U m) : Seed U := fun a => (earliest r a,r.2 a)

def relabel (f g : Seed U) (m : ℕ) : Pop U m → Pop U m
  | .inl (a,j) => .inl (a,Equiv.swap (f a).1 (g a).1 j)
  | .inr k => .inr k

theorem invol (f g : Seed U) (m : ℕ) : Function.Involutive (relabel f g m) := by
  rintro (⟨a,j⟩|k) <;> simp [relabel]

def changeDraw (f g : Seed U) (r : Raw U m) : Raw U m :=
  ⟨(Equiv.mk _ _ (invol f g m) (invol f g m)).trans r.1,
    fun a => Equiv.swap (f a).2 (g a).2 (r.2 a)⟩

theorem twice (f g : Seed U) : Function.Involutive (changeDraw (m:=m) f g) := by
  intro r
  apply Prod.ext
  · ext a
    change r.1 (relabel f g m (relabel f g m a)) = r.1 a
    rw [invol f g m a]
  · funext i
    simp [changeDraw]

theorem transport (f g : Seed U) (r : Raw U m) (hf : draw r = f) :
    draw (changeDraw f g r) = g := by
  funext a
  have old : earliest r a = (f a).1 := by rw [← hf]; rfl
  have snd : r.2 a = (f a).2 := by rw [← hf]; rfl
  apply Prod.ext
  · let t := changeDraw f g r
    have h : ∀ j, pos t (.inl (a,j)) =
        pos r (.inl (a,Equiv.swap (f a).1 (g a).1 j)) := fun _ => rfl
    have z := first t a (g a).1
    have y := first r a (Equiv.swap (f a).1 (g a).1 (earliest t a))
    rw [h,h,Equiv.swap_apply_right] at z
    rw [old] at y
    have eq := pos_inj r (le_antisymm z y)
    have e : Equiv.swap (f a).1 (g a).1 (earliest t a) = (f a).1 :=
      congrArg Prod.snd (Sum.inl.inj eq)
    change earliest t a = (g a).1
    apply (Equiv.swap (f a).1 (g a).1).injective
    rw [e,Equiv.swap_apply_right]
  · simp [draw,changeDraw,snd]

def outcomes (m : ℕ) (f : Seed U) :=
  (univ : Finset (Raw U m)).filter (fun r => draw r = f)

theorem equal_size (m : ℕ) (f g : Seed U) :
    (outcomes m f).card = (outcomes m g).card := by
  have h (f g : Seed U) : (outcomes m f).card ≤ (outcomes m g).card := by
    apply card_le_card_of_injOn (changeDraw f g) _ (twice f g).injective.injOn
    intro r hr
    exact mem_filter.mpr ⟨mem_univ _,transport f g r (mem_filter.mp hr).2⟩
  exact le_antisymm (h f g) (h g f)

theorem grouped (m : ℕ) (z : Seed U → ℝ) :
    ∑ r : Raw U m, z (draw r) =
      ((outcomes m (fun _ : ↥U => win)).card:ℝ) * ∑ f : Seed U, z f := by
  rw [← sum_fiberwise_of_maps_to (fun r (_ : r ∈ (univ : Finset (Raw U m))) =>
    mem_univ (draw r)) (fun r => z (draw r)),mul_sum]
  apply sum_congr rfl
  intro f _
  have eq : ∑ r ∈ outcomes m f, z (draw r) = ∑ _r ∈ outcomes m f, z f :=
    sum_congr rfl (fun r hr => congrArg z (mem_filter.mp hr).2)
  change ∑ r ∈ outcomes m f, z (draw r) = _
  rw [eq,sum_const,nsmul_eq_mul,equal_size m f (fun _ => win)]

theorem uniform (m : ℕ) (z : Seed U → ℝ) :
    (∑ r : Raw U m, z (draw r)) / Fintype.card (Raw U m) =
      (∑ f : Seed U, z f) / Fintype.card (Seed U) := by
  have e := grouped m (fun _ : Seed U => (1:ℝ))
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at e
  have pos : 0 < (Fintype.card (Raw U m):ℝ) := by exact_mod_cast Fintype.card_pos
  have pos' : 0 < (Fintype.card (Seed U):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_eq_div_iff pos.ne' pos'.ne',grouped,e]
  ring
end
end Leiden.Shuffle
