import Cube
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedVariables false
namespace Binary.Tab
variable {X I A : Type} (t : Tab X I A) (R : Finset X) (D : Finset I)

theorem alignment (h : t.Two R D) (r : R.card = 2^(D.card-1)) :
    ∀ j ∈ D, ∀ x ∈ R, ∀ y ∈ R, t.a x j = t.a y j := by
  intro j hj
  have th : Cube.Thin t.b R (D.erase j) := by
    intro x hx y hy ne
    obtain ⟨k,hk,n,c⟩ := h x hx y hy ne j
    exact ⟨k,mem_erase.mpr ⟨n,hk⟩,c.2⟩
  have sa : Cube.Safe t.b (fun x => t.a x j) R (D.erase j) := by
    intro x hx y hy e i
    obtain ⟨k,hk,n,c⟩ := h x hx y hy (by rintro rfl;exact e rfl) i
    exact ⟨k,mem_erase.mpr ⟨by rintro rfl;exact e c.1,hk⟩,n,c.2⟩
  exact Cube.constant _ _ _ _ th sa (by rw [card_erase_of_mem hj,r])
#print axioms alignment
