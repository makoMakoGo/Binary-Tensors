import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Jacobian
open MvPolynomial Finset Filter
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
namespace Aff
abbrev P (ι : Type) := MvPolynomial ι ℝ
abbrev E (ι : Type) := ι → ℝ
variable {ι κ η : Type}
def run (f : κ → P ι) (x : E ι) : E κ := fun i => eval x (f i)
def van (S : Set (E ι)) (p : P ι) := ∀ x ∈ S, eval x p = 0
def zcl (S : Set (E ι)) : Set (E ι) := {x | ∀ p, van S p → eval x p = 0}
def primeSet (S : Set (E ι)) := S.Nonempty ∧
  ∀ p q, van S (p*q) → van S p ∨ van S q
def free (S : Set (E ι)) (g : κ → P ι) :=
  ∀ p : P κ, (∀ x ∈ S, eval (run g x) p = 0) → p = 0
def upper (S : Set (E ι)) (n : ℕ) :=
  ∀ {κ : Type} [Fintype κ] (g : κ → P ι), free S g → Fintype.card κ ≤ n
def lower (S : Set (E ι)) (n : ℕ) :=
  ∃ (κ : Type) (_ : Fintype κ) (g : κ → P ι), Fintype.card κ = n ∧ free S g
def dimEq (S : Set (E ι)) (n : ℕ) := upper S n ∧ lower S n
theorem sub (S : Set (E ι)) : S ⊆ zcl S := fun x hx _ hp => hp x hx
theorem substEval (g : κ → P ι) (x : E ι) (p : P κ) :
    eval x (aeval g p) = eval (run g x) p := by
  have h : (eval x).comp (aeval g).toRingHom = eval (run g x) := by
    ext i <;> simp [run]
  exact DFunLike.congr_fun h p
theorem rem {S : Set (E ι)} {g : κ → P ι} (h : free (zcl S) g) : free S g := by
  intro p hp
  apply h
  intro x hx
  rw [← substEval]
  exact hx _ (fun y hy => by rw [substEval];exact hp y hy)
theorem freeMono {S T : Set (E ι)} (e : S ⊆ T) {g : κ → P ι} (h : free S g) :
    free T g := fun p hp => h p (fun x hx => hp x (e hx))
theorem upperImage [Fintype ι] (f : κ → P ι) :
    upper (zcl (Set.range (run f))) (Fintype.card ι) := by
  intro η inst g h
  have alg : AlgebraicIndependent ℝ (fun i => aeval f (g i)) := by
    apply algebraicIndependent_iff.mpr
    intro p hp
    apply rem h p
    rintro _ ⟨x,rfl⟩
    have eq : run g (run f x) = run (fun i => aeval f (g i)) x := by
      funext i;exact (substEval f x (g i)).symm
    rw [eq,← substEval,hp,map_zero]
  have e := alg.cardinalMk_le_trdeg
  rw [trdeg_of_isDomain, Cardinal.lift_id,Cardinal.mk_fintype,Cardinal.mk_fintype] at e
  exact_mod_cast e
theorem primeImage (f : κ → P ι) : primeSet (zcl (Set.range (run f))) := by
  refine ⟨⟨_,sub _ (Set.mem_range_self (f:=run f) 0)⟩,?_⟩
  have conv : ∀ p : P κ, aeval f p = 0 → van (zcl (Set.range (run f))) p := by
    intro p hp x hx
    apply hx p
    rintro _ ⟨y,rfl⟩
    rw [← substEval,hp,map_zero]
  intro p q hv
  have hz : aeval f (p*q) = 0 := by
    apply MvPolynomial.funext; intro x
    rw [substEval,map_zero]
    exact hv _ (sub _ (Set.mem_range_self (f:=run f) x))
  rw [map_mul,mul_eq_zero] at hz
  exact hz.imp (conv p) (conv q)
theorem upperUnion {α : Type} [Fintype α] (S : α → Set (E ι)) {n : ℕ}
    (h : ∀ i, upper (S i) n) : upper (zcl (⋃ i, S i)) n := by
  intro κ inst g hg
  by_contra b
  have w : ∀ i, ∃ p : P κ, (∀ x ∈ S i, eval (run g x) p = 0) ∧ p ≠ 0 := by
    intro i
    have e : ¬free (S i) g := fun he => b (h i g he)
    unfold free at e
    push Not at e
    exact e
  choose p hp pn using w
  apply ((prod_ne_zero_iff (s:=univ) (f:=p)).mpr (fun i _ => pn i))
  apply rem hg
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) (hp i x hi)
theorem linearPoly [Fintype κ] (L : E κ →ₗ[ℝ] E ι) :
    ∃ g : ι → P κ, run g = L := by
  refine ⟨fun i => ∑ j, X j * C (L (Pi.basisFun ℝ κ j) i),?_⟩
  funext x i
  have a := congrArg (fun y => L y i) ((Pi.basisFun ℝ κ).sum_repr x)
  simp only [map_sum,map_smul,Pi.basisFun_repr,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at a
  simpa only [run,map_sum,map_mul,eval_C,eval_X] using a
theorem lowerImage [Fintype ι] [Fintype κ] (f : κ → P ι) (x : E ι)
    (inj : ∀ v, fderiv ℝ (run f) x v = 0 → v=0) :
    lower (zcl (Set.range (run f))) (Fintype.card ι) := by
  let D := fderiv ℝ (run f) x
  have hk : LinearMap.ker D.toLinearMap = ⊥ := LinearMap.ker_eq_bot'.mpr inj
  obtain ⟨L,hl⟩ := LinearMap.exists_leftInverse_of_injective D.toLinearMap hk
  let A := LinearMap.toContinuousLinearMap L
  have diff : ContDiff ℝ 1 (run f) :=
    contDiff_pi.mpr (fun i => (AnalyticOnNhd.eval_mvPolynomial (f i)).contDiff)
  have der : HasStrictFDerivAt (run f) D x := diff.hasStrictFDerivAt one_ne_zero
  have su : LinearMap.range (A.comp D).toLinearMap = ⊤ := by
    change LinearMap.range (L.comp D.toLinearMap) = ⊤
    rw [hl,LinearMap.range_id]
  have near := (A.hasStrictFDerivAt.comp x der).map_nhds_eq_of_surj su
  obtain ⟨g,hg⟩ := linearPoly L
  refine ⟨ι,inferInstance,g,rfl,?_⟩
  apply freeMono (sub _)
  intro p hp
  have he : (fun y => eval y p) =ᶠ[𝓝 (A (run f x))] (fun _ => (0:ℝ)) := by
    rw [← near]
    apply Filter.eventually_map.mpr
    filter_upwards with y
    have := hp _ (Set.mem_range_self (f:=run f) y)
    rw [hg] at this
    exact this
  have ez := (AnalyticOnNhd.eval_mvPolynomial p).eq_of_eventuallyEq analyticOnNhd_const he
  apply MvPolynomial.funext; intro y; rw [map_zero]; exact congrFun ez y
#print axioms lowerImage
#print axioms upperImage
#print axioms upperUnion
#print axioms primeImage
