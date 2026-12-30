import Geometry
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
noncomputable section
open Finset Aff MvPolynomial
open scoped Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
namespace Jac.Frames
variable {R I A : Type} [Fintype R] [Fintype I] [DecidableEq I] [DecidableEq R]
variable (F : Frames R I A) (w u : R → ℝ) (a : A → ℝ)
def slope (r : R) (z : I → Fin 2) (j : I) (s : ℝ) :=
  F.x r j (z j) + (s * a (F.label r j)) * F.v r j (z j)
def line (z : I → Fin 2) (s : ℝ) :=
  ∑ r, (w r + s * u r) * ∏ j, F.slope a r z j s

theorem slopeDeriv (r : R) (z : I → Fin 2) (j : I) :
    HasDerivAt (F.slope a r z j) (a (F.label r j) * F.v r j (z j)) 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).mul_const (a (F.label r j))
  simpa only [slope,one_mul] using! (h.mul_const (F.v r j (z j))).const_add (F.x r j (z j))
theorem slopeRow (r : R) (z : I → Fin 2) :
    HasDerivAt (fun s => ∏ j, F.slope a r z j s)
      (∑ i, a (F.label r i) * F.g r i z) 0 := by
  have h := HasDerivAt.fun_finsetProd (u:=univ) (fun i _ => F.slopeDeriv a r z i)
  convert! h using 1
  apply sum_congr rfl
  intro i _
  change a (F.label r i) * (∏ j, (if j=i then F.v r j else F.x r j) (z j)) = _
  rw [←mul_prod_erase univ _ (mem_univ i)]
  simp only [ite_true,smul_eq_mul]
  have e : (∏ j ∈ univ.erase i, (if j=i then F.v r j else F.x r j) (z j)) =
      ∏ j ∈ univ.erase i, F.slope a r z j 0 := by
    apply prod_congr rfl; intro j hj; simp [slope,(mem_erase.mp hj).1]
  rw [e];ring

theorem lineDeriv (z : I → Fin 2) :
    HasDerivAt (F.line w u a z) (F.differential w u a z) 0 := by
  have h := HasDerivAt.fun_sum (u:=univ) (fun r _ =>
    ((hasDerivAt_const (0:ℝ) (w r)).add ((hasDerivAt_id' (0:ℝ)).mul_const (u r))).mul
      (F.slopeRow a r z))
  convert! h using 1
  simp only [differential,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,zero_add,
    one_mul,zero_mul,add_zero,sum_add_distrib]
  congr 1
  · apply sum_congr rfl;intro r _;simp [slope,U,tensor]
  rw [sum_comm];apply sum_congr rfl;intro r _;rw [mul_sum]
  apply sum_congr rfl;intro j _;ring

def chart (z : I → Fin 2) : P (R ⊕ A) :=
  ∑ r, X (.inl r) * ∏ i, (C (F.x r i (z i)) + X (.inr (F.label r i)) * C (F.v r i (z i)))
def base (w : R → ℝ) : E (R ⊕ A) := Sum.elim w (fun _ => 0)
theorem expansion (v : E (R ⊕ A)) (z : I → Fin 2) (s : ℝ) :
    run F.chart (base w + s • v) z =
    F.line w (v ∘ Sum.inl) (v ∘ Sum.inr) z s := by
  simp [run,chart,base,line,slope,map_prod,map_sum]
variable [Fintype A]
theorem jac [Nonempty I] (hw : eval w F.cert ≠ 0) (v : E (R ⊕ A))
    (hv : fderiv ℝ (run F.chart) (base w) v = 0) : v = 0 := by
  have diff : ContDiff ℝ 1 (run F.chart) :=
    contDiff_pi.mpr (fun i => (AnalyticOnNhd.eval_mvPolynomial (F.chart i)).contDiff)
  have hd := (diff.differentiable one_ne_zero (base w)).hasFDerivAt
  have he : F.differential w (v ∘ Sum.inl) (v ∘ Sum.inr) = 0 := by
    funext z
    have lin : HasDerivAt (fun s : ℝ => base w + s • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (base w)
    have der : HasFDerivAt (run F.chart) (fderiv ℝ (run F.chart) (base w)) (base w + (0:ℝ) • v) := by rw [zero_smul,add_zero];exact hd
    have dl := der.comp_hasDerivAt (f:=fun s : ℝ => base w + s • v) 0 lin
    rw [hv] at dl
    have p := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I → Fin 2 => ℝ) z).hasFDerivAt.comp_hasDerivAt 0 dl
    change HasDerivAt (fun s : ℝ => run F.chart (base w + s • v) z) 0 0 at p
    simp only [F.expansion] at p
    exact (F.lineDeriv w (v ∘ Sum.inl) (v ∘ Sum.inr) z).unique p
  obtain ⟨hu,ha⟩ := F.trivialKernel hw _ _ he
  funext c
  cases c with
  | inl r => exact congrFun hu r
  | inr b => exact congrFun ha b
def variety := zcl (Set.range (run F.chart))
theorem chartDim [Nonempty I] :
    primeSet F.variety ∧ dimEq F.variety (Fintype.card R + Fintype.card A) := by
  obtain ⟨p,hp⟩ := F.exists_good
  rw [← Fintype.card_sum]
  exact ⟨primeImage _,upperImage _,lowerImage _ (base p) (F.jac p hp)⟩
#print axioms chartDim
