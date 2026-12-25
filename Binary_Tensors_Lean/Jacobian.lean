import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
open Matrix Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
namespace Jac
variable {R I A : Type} [Fintype R] [Fintype I] [DecidableEq I] [DecidableEq R]

abbrev V (I : Type) := (I → Fin 2) → ℝ
abbrev P (R : Type) := MvPolynomial R ℝ
def tensor (x : I → Fin 2 → ℝ) : V I := fun w => ∏ i, x i (w i)
theorem inner (x y : I → Fin 2 → ℝ) :
    tensor x ⬝ᵥ tensor y = ∏ i, (x i ⬝ᵥ y i) := by
  unfold dotProduct tensor
  rw [Fintype.prod_sum (κ:=fun _ : I => Fin 2) (fun i j => x i j * y i j)]
  simp only [prod_mul_distrib]
structure Frames (R I A : Type) where
  x : R → I → Fin 2 → ℝ
  v : R → I → Fin 2 → ℝ
  label : R → I → A
  used : ∀ a, ∃ r j, label r j = a
  xx : ∀ r i, x r i ⬝ᵥ x r i = 1
  vv : ∀ r i, v r i ⬝ᵥ v r i = 1
  vx : ∀ r i, v r i ⬝ᵥ x r i = 0
  two : ∀ r s, r ≠ s → ∀ j : I, ∃ i, i ≠ j ∧ label r i = label s i ∧ x r i ⬝ᵥ x s i = 0
namespace Frames
variable (F : Frames R I A)
def U (r : R) := tensor (F.x r)
def g (r : R) (i : I) := tensor fun j => if j=i then F.v r j else F.x r j
theorem selfG (r : R) (i j : I) : F.g r i ⬝ᵥ F.g r j = if i=j then 1 else 0 := by
  unfold g; rw [inner]
  by_cases h : i=j
  · subst j; simp only [if_pos rfl]
    apply prod_eq_one
    intro k _
    split <;> simp [F.vv,F.xx]
  rw [if_neg h]
  apply prod_eq_zero (mem_univ i)
  simp [h,F.vx]
theorem GU (r s : R) (i : I) : F.g r i ⬝ᵥ F.U s = 0 := by
  unfold g U; rw [inner]
  by_cases h : r=s
  · subst s; apply prod_eq_zero (mem_univ i); simp [F.vx]
  obtain ⟨k,n,_,z⟩ := F.two r s h i
  apply prod_eq_zero (mem_univ k); simpa [n] using z
theorem UU [Nonempty I] (r s : R) : F.U r ⬝ᵥ F.U s = if r=s then 1 else 0 := by
  unfold U; rw [inner]
  by_cases h : r=s
  · subst s; simp [F.xx]
  rw [if_neg h]
  obtain ⟨k,_,_,z⟩ := F.two r s h (Classical.arbitrary I)
  exact prod_eq_zero (mem_univ k) z
theorem link (r s : R) (i j : I) (h : F.label r j ≠ F.label s j) :
    F.g r i ⬝ᵥ F.g s j = 0 := by
  obtain ⟨k,n,e,z⟩ := F.two r s (by rintro rfl;exact h rfl) i
  have kj : k ≠ j := by rintro rfl; exact h e
  unfold g;rw [inner];apply prod_eq_zero (mem_univ k)
  simpa [n,kj] using z

def block (r : R) : Matrix I I (P R) := fun i j =>
  ∑ s, MvPolynomial.X s * MvPolynomial.C (F.g r i ⬝ᵥ F.g s j)
def cert : P R := ∏ r, (F.block r).det
theorem specialize (r : R) :
    (MvPolynomial.eval (fun s => if r=s then (1:ℝ) else 0)).mapMatrix (F.block r) = 1 := by
  ext i j
  rw [RingHom.mapMatrix_apply,Matrix.map_apply]
  simp [block,map_sum,ite_mul,F.selfG,Matrix.one_apply]
theorem cert_ne : F.cert ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro r _ h
  have e := congrArg (MvPolynomial.eval (fun s => if r=s then (1:ℝ) else 0)) h
  rw [RingHom.map_det,F.specialize,det_one,map_zero] at e
  exact one_ne_zero e

theorem exists_good : ∃ w : R → ℝ, MvPolynomial.eval w F.cert ≠ 0 := by
  apply Classical.byContradiction;intro h
  apply F.cert_ne
  apply MvPolynomial.funext
  intro w
  rw [map_zero];exact Classical.byContradiction fun e => h ⟨w,e⟩

def differential (w u : R → ℝ) (a : A → ℝ) : V I :=
  (∑ s, u s • F.U s) + ∑ j, ∑ s, (w s * a (F.label s j)) • F.g s j

theorem dotSum {K : Type} [Fintype K] (v : V I) (f : K → V I) :
    v ⬝ᵥ (∑ k, f k) = ∑ k, v ⬝ᵥ f k := by
  simp only [dotProduct,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem project (r : R) (w u : R → ℝ) (a : A → ℝ) (i : I) :
    F.g r i ⬝ᵥ F.differential w u a =
     ((MvPolynomial.eval w).mapMatrix (F.block r) *ᵥ (fun j => a (F.label r j))) i := by
  rw [differential,dotProduct_add,dotSum,dotSum]
  simp only [dotProduct_smul,F.GU,smul_zero,sum_const_zero,zero_add]
  rw [Matrix.mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  rw [dotSum,RingHom.mapMatrix_apply,Matrix.map_apply]
  simp only [block,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,sum_mul]
  apply sum_congr rfl
  intro s _
  rw [dotProduct_smul,smul_eq_mul]
  by_cases h : F.label r j=F.label s j
  · rw [h];ring
  rw [F.link r s i j h];ring


theorem trivialKernel [Nonempty I] {w : R → ℝ} (hw : MvPolynomial.eval w F.cert ≠ 0)
    (u : R → ℝ) (a : A → ℝ) (h : F.differential w u a = 0) :
    u = 0 ∧ a = 0 := by
  have az : a = 0 := by
    funext b
    obtain ⟨r,j,rfl⟩ := F.used b
    have good : IsUnit ((MvPolynomial.eval w).mapMatrix (F.block r)) := by
      apply (Matrix.isUnit_iff_isUnit_det _).mpr
      rw [←RingHom.map_det,isUnit_iff_ne_zero]
      unfold cert at hw; rw [map_prod] at hw
      exact prod_ne_zero_iff.mp hw r (mem_univ r)
    have e : (fun i => a (F.label r i)) = (0 : I → ℝ) := by
      apply Matrix.mulVec_injective_of_isUnit good
      rw [Matrix.mulVec_zero]
      funext i
      rw [←F.project r w u a i,h,dotProduct_zero];rfl
    exact congrFun e j
  subst a
  refine ⟨?_,rfl⟩
  simp only [differential,Pi.zero_apply,mul_zero,zero_smul,sum_const_zero,add_zero] at h
  funext r
  have q := congrArg (fun v => F.U r ⬝ᵥ v) h
  dsimp only at q
  rw [dotSum,dotProduct_zero] at q
  simpa [dotProduct_smul,F.UU,smul_eq_mul,mul_ite] using q

#print axioms exists_good
#print axioms trivialKernel

