import Filtration
open Aff Binary Binary.Tab Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
namespace Plane
abbrev V := Fin 2 → ℝ
def axis (b : Bool) (s : ℝ) : V := fun i => xaxis b i + s * vaxis b i
theorem nonzero (b : Bool) (s : ℝ) : axis b s ≠ 0 := by
  intro h
  have u := congrFun h 0
  have v := congrFun h 1
  cases b <;> simp [axis,xaxis,vaxis] at u v
theorem splitV (v : V) (h : v ≠ 0) :
    ∃ (s : ℝ) (b : Bool) (c : ℝ), 0 ≤ s ∧ c ≠ 0 ∧ v = c • axis b s := by
  have eq : v 0 = 0 → v 1 ≠ 0 := by
    intro a b;apply h;funext i;fin_cases i <;> assumption
  by_cases x : v 0 = 0
  · refine ⟨0,true,v 1,le_rfl,eq x,?_⟩
    funext i;fin_cases i <;> simp [axis,xaxis,vaxis,x]
  by_cases q : 0 ≤ v 1 / v 0
  · refine ⟨_,false,v 0,q,x,?_⟩
    funext i;fin_cases i <;> simp [axis,xaxis,vaxis,mul_div_cancel₀ _ x]
  have y : v 1 ≠ 0 := by intro e; simp [e] at q
  have hn : 0 ≤ -(v 0 / v 1) := by
    rw [← inv_div]; exact neg_nonneg.mpr (inv_nonpos.mpr (le_of_not_ge q))
  refine ⟨_,true,v 1,hn,y,?_⟩
  funext i;fin_cases i <;> simp [axis,xaxis,vaxis,mul_div_cancel₀ _ y]
theorem same {s t c d : ℝ} {b a : Bool} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hc : c ≠ 0) (hd : d ≠ 0) (e : (c • axis b s) ⬝ᵥ (d • axis a t) = 0) :
    s=t ∧ b ≠ a := by
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at e
  have h := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hc)).resolve_left hd
  cases b <;> cases a <;> simp [axis,xaxis,vaxis,dotProduct,Fin.sum_univ_two] at h ⊢ <;>
    nlinarith [mul_nonneg hs ht]
theorem perp (s : ℝ) {a b : Bool} (h : a ≠ b) : axis a s ⬝ᵥ axis b s = 0 := by
  cases a <;> cases b <;> simp [axis,xaxis,vaxis,dotProduct,Fin.sum_univ_two] at *
#print axioms splitV
#print axioms same
