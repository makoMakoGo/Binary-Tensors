import Equality
import Mathlib.Data.Finset.Powerset
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedVariables false
namespace Cube
variable {X I A : Type} (b : X → I → Bool) (p : X → A) (R : Finset X) (D : Finset I)
def Thin := ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∃ j ∈ D, b x j ≠ b y j
def Safe := ∀ x ∈ R, ∀ y ∈ R, p x ≠ p y → ∀ i : I, ∃ j ∈ D, j ≠ i ∧ b x j ≠ b y j
theorem constant (h : Thin b R D) (s : Safe b p R D) (full : R.card = 2^D.card) :
    ∀ x ∈ R, ∀ y ∈ R, p x = p y := by
  let w := fun x => D.filter (fun j => b x j = true)
  have inj : Set.InjOn w R := by
    intro x hx y hy e
    by_contra n
    obtain ⟨j,hj,z⟩ := h x hx y hy n
    have eq : j ∈ w x ↔ j ∈ w y := by rw [e]
    simp only [w,mem_filter,hj,true_and] at eq
    cases u : b x j <;> cases v : b y j <;> simp_all
  have cover : R.image w = D.powerset := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      exact mem_powerset.mpr (filter_subset _ _)
    rw [card_image_iff.mpr inj,card_powerset,full]
  obtain ⟨o,ho,eo⟩ := mem_image.mp (show ∅ ∈ R.image w by rw [cover];simp)
  have step : ∀ a : Finset I, ∀ x ∈ R, w x = a → p x = p o := by
    intro a
    induction a using Finset.induction_on with
    | empty => intro x hx e; rw [inj hx ho (e.trans eo.symm)]
    | @insert i a _ ih =>
      intro x hx e
      have sub : a ⊆ D := (subset_insert i a).trans (e ▸ (show w x ⊆ D from filter_subset _ _))
      obtain ⟨y,hy,ey⟩ := mem_image.mp (show a ∈ R.image w by rw [cover];exact mem_powerset.mpr sub)
      rw [←ih y hy ey]
      by_contra ne
      obtain ⟨j,hj,ji,d⟩ := s x hx y hy ne i
      have eq : j ∈ w x ↔ j ∈ w y := by rw [e,ey];simp [ji]
      simp only [w,mem_filter,hj,true_and] at eq
      cases u : b x j <;> cases v : b y j <;> simp_all
  intro x hx y hy
  exact (step _ x hx rfl).trans (step _ y hy rfl).symm
