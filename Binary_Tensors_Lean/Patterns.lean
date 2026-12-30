import Dense
import Sharp
import Mathlib.Tactic.FinCases
open Finset Aff
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
namespace Binary.Tab
variable {X I A : Type} (t : Binary.Tab X I A) (R : Finset X) (D : Finset I)
def xaxis (b : Bool) : Fin 2 → ℝ := if b then ![0,1] else ![1,0]
def vaxis (b : Bool) : Fin 2 → ℝ := if b then ![-1,0] else ![0,1]
def frames (h : t.Two R D) : Jac.Frames R D (t.M R D) where
  x r i := xaxis (t.b r i)
  v r i := vaxis (t.b r i)
  label r i := ⟨t.a r i, t.mem R D r.2 i.2⟩
  used := by
    intro a
    obtain ⟨hi,x,hx,e⟩ := t.get R D a.property
    exact ⟨⟨x,hx⟩,⟨_,hi⟩,Subtype.ext e⟩
  xx := by intro r i; cases t.b r i <;> simp [xaxis,dotProduct,Fin.sum_univ_two]
  vv := by intro r i; cases t.b r i <;> simp [vaxis,dotProduct,Fin.sum_univ_two]
  vx := by intro r i; cases t.b r i <;> simp [vaxis,xaxis,dotProduct,Fin.sum_univ_two]
  two := by
    intro r s n j
    obtain ⟨i,hi,e,h1,h2⟩ := h r r.2 s s.2 (fun a => n (Subtype.ext a)) j
    refine ⟨⟨i,hi⟩,fun m => e (congrArg Subtype.val m),Subtype.ext h1,?_⟩
    change xaxis (t.b r i) ⬝ᵥ xaxis (t.b s i) = 0
    cases br : t.b r i <;> cases bs : t.b s i <;> simp [br,bs,xaxis,dotProduct,Fin.sum_univ_two] at *
def locus (h : t.Two R D) := zcl (Set.range (run (t.frames R D h).hom))
theorem dimension (h : t.Two R D) (hd : D.Nonempty) :
    primeSet (t.locus R D h) ∧ dimEq (t.locus R D h) (R.card+(t.M R D).card) := by
  obtain ⟨j,hj⟩ := hd
  have : Nonempty ↥D := ⟨⟨j,hj⟩⟩
  unfold locus
  rw [Jac.Frames.full]
  simpa only [Fintype.card_coe] using (t.frames R D h).chartDim
#print axioms dimension
