import Jacobian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
noncomputable section
open Finset
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
namespace Jac.Frames
variable {R I A : Type} [Fintype R] [Fintype I] [DecidableEq I] [DecidableEq R]
variable (F : Frames R I A) (w u : R → ℝ) (a : A → ℝ)
def factor (r : R) (z : I → Fin 2) (j : I) (s : ℝ) :=
  Real.cos (s * a (F.label r j)) * F.x r j (z j) +
  Real.sin (s * a (F.label r j)) * F.v r j (z j)
def path (z : I → Fin 2) (s : ℝ) :=
  ∑ r, (w r + s * u r) * ∏ j, F.factor a r z j s

theorem factorDeriv (r : R) (z : I → Fin 2) (j : I) :
    HasDerivAt (F.factor a r z j) (a (F.label r j) * F.v r j (z j)) 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).mul_const (a (F.label r j))
  simpa [factor] using (h.cos.mul_const (F.x r j (z j))).add (h.sin.mul_const (F.v r j (z j)))

theorem rowDeriv (r : R) (z : I → Fin 2) :
    HasDerivAt (fun s => ∏ j, F.factor a r z j s)
      (∑ i, a (F.label r i) * F.g r i z) 0 := by
  have h := HasDerivAt.finset_prod (u:=univ) (fun i _ => F.factorDeriv a r z i)
  convert h using 1
  apply sum_congr rfl
  intro i _
  change a (F.label r i) * (∏ j, (if j=i then F.v r j else F.x r j) (z j)) = _
  rw [←mul_prod_erase univ _ (mem_univ i)]
  simp only [if_pos rfl,if_true,smul_eq_mul]
  have e : (∏ j ∈ univ.erase i, (if j=i then F.v r j else F.x r j) (z j)) =
      ∏ j ∈ univ.erase i, F.factor a r z j 0 := by
    apply prod_congr rfl; intro j hj; simp [factor,(mem_erase.mp hj).1]
  rw [e];ring

theorem pathDeriv (z : I → Fin 2) :
    HasDerivAt (F.path w u a z) (F.differential w u a z) 0 := by
  have h := HasDerivAt.sum (u:=univ) (fun r _ =>
    ((hasDerivAt_const (0:ℝ) (w r)).add ((hasDerivAt_id' (0:ℝ)).mul_const (u r))).mul
      (F.rowDeriv a r z))
  convert h using 1
  simp only [differential,Pi.add_apply,sum_apply,Pi.smul_apply,smul_eq_mul,zero_add,
    one_mul,zero_mul,add_zero,sum_add_distrib]
  congr 1
  · apply sum_congr rfl;intro r _;simp [factor,U,tensor]
  rw [sum_comm];apply sum_congr rfl;intro r _;rw [mul_sum]
  apply sum_congr rfl;intro j _;ring

theorem fullTangent [Nonempty I] :
    ∃ q : P R, q ≠ 0 ∧ (∃ p : R → ℝ, MvPolynomial.eval p q ≠ 0) ∧
    ∀ p : R → ℝ, MvPolynomial.eval p q ≠ 0 → ∀ du da,
      (∀ z, HasDerivAt (F.path p du da z) 0 0) → du=0 ∧ da=0 := by
  refine ⟨F.cert,F.cert_ne,F.exists_good,?_⟩
  intro p hp du da h
  apply F.trivialKernel hp
  funext z; exact (F.pathDeriv p du da z).unique (h z)
#print axioms fullTangent

