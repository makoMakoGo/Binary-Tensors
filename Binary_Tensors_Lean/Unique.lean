import Gram
import Mathlib.Tactic.Linarith
noncomputable section
open Finset Jac
open scoped Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace Gram
variable {I : Type} [Fintype I] [DecidableEq I]

theorem symD (T : V I) (al : aligned T) (j : I) (a b : B) : D T j a b = D T j b a := by
  obtain ⟨F,c,hf,mc,rfl⟩ := al
  unfold D;rw [gramRot F hf c mc,gramRot F hf c mc j b a]
  simp only [eq_comm (a:=a) (b:=b)]
  congr 2;apply sum_congr rfl;intro k _;ring

theorem eigsep (T : V I) (al : aligned T) (F G : Frame I) (δ ε : I → ℝ)
    (e : eigen T F δ) (f : eigen T G ε) (i : I) (a b : B)
    (n : ∑ k, F i a k * G i b k ≠ 0) :
    δ i * signB a = ε i * signB b := by
  apply mul_right_cancel₀ n
  rw [mul_sum,mul_sum]
  calc
    _ = ∑ k, ∑ j, D T i k j * F i a j * G i b k := by
      apply sum_congr rfl; intro k _; rw [←sum_mul,e]; ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro k _
      rw [mul_left_comm,←f,mul_sum]
      apply sum_congr rfl;intro j _
      rw [symD T al i j k];ring

theorem matchTerms (F G : Frame I) (c d : V I) (hf : orth F) (hg : orth G)
    (mc : mono c) (md : mono d) (eq : rot F c = rot G d)
    (δ : I → ℝ) (e : eigen (rot F c) F δ) (nz : ∀ i, δ i ≠ 0)
    (w : W I) (cw : c w ≠ 0) :
    ∃ v : W I, d v ≠ 0 ∧ (∀ z, c w * simple F w z = d v * simple G v z) := by
  let T := rot F c
  have al : aligned T := ⟨F,c,hf,mc,rfl⟩
  obtain ⟨ε,f⟩ := eigenRot G hg d md
  rw [←eq] at f
  let dot := fun (u v : W I) => ∑ z, simple F u z * simple G v z
  have ev : ∀ u v, dot u v ≠ 0 → ∀ i, δ i * signB (u i) = ε i * signB (v i) := by
    intro u v h i
    apply eigsep T al F G δ ε e f i _ _
    intro z; apply h
    change tensor (fun k => F k (u k)) ⬝ᵥ tensor (fun k => G k (v k)) = 0
    rw [inner];exact prod_eq_zero (mem_univ i) z
  have coeff : ∀ u, c u = ∑ v, d v * dot u v := by
    intro u
    have a := unique F hf c u
    rw [eq] at a;rw [←a]
    unfold rot dot
    simp_rw [sum_mul,mul_sum];rw [sum_comm]
    apply sum_congr rfl;intro v _
    apply sum_congr rfl;intro z _;ring
  have nzv : ∃ v, d v ≠ 0 ∧ dot w v ≠ 0 := by
    apply Classical.byContradiction;intro bad;apply cw;rw [coeff]
    apply sum_eq_zero;intro v _
    by_cases h : d v = 0
    · rw [h,zero_mul]
    rw [show dot w v = 0 from Classical.byContradiction fun n => bad ⟨v,h,n⟩,mul_zero]
  obtain ⟨v,dv,z⟩ := nzv
  have εnz : ∀ i, ε i ≠ 0 := by
    intro i n
    have a := ev w v z i
    rw [n,zero_mul] at a
    exact (mul_ne_zero (nz i) (show signB (w i) ≠ 0 by unfold signB;split <;> simp)) a
  have inj : Function.Injective signB := by
    intro a b h;fin_cases a <;> fin_cases b <;> norm_num [signB] at h ⊢
  have c1 : c w = d v * dot w v := by
    rw [coeff];apply Fintype.sum_eq_single
    intro v' n
    have zero : dot w v'=0 := by
      apply Classical.byContradiction;intro nv
      apply n;funext i;apply inj;apply mul_left_cancel₀ (εnz i)
      exact (ev w v' nv i).symm.trans (ev w v z i)
    rw [zero,mul_zero]
  have d1 : d v = c w * dot w v := by
    have aux : d v = ∑ u, c u * dot u v := by
      have a := unique G hg d v
      rw [←eq] at a;rw [←a];unfold rot dot
      simp_rw [sum_mul,mul_sum];rw [sum_comm]
      apply sum_congr rfl;intro u _
      apply sum_congr rfl;intro y _;ring
    rw [aux];apply Fintype.sum_eq_single
    intro u n
    have zero : dot u v=0 := by
      apply Classical.byContradiction;intro nv
      apply n;funext i;apply inj;apply mul_left_cancel₀ (nz i)
      exact (ev u v nv i).trans (ev w v z i).symm
    rw [zero,mul_zero]
  have norm : ∀ H : Frame I, orth H → ∀ u : W I, ∑ y, simple H u y * simple H u y = 1 := by
    intro H hh u
    change tensor (fun k => H k (u k)) ⬝ᵥ tensor (fun k => H k (u k)) = 1
    rw [inner];apply prod_eq_one;intro i _
    exact (hh i _ _).trans (if_pos rfl)
  have quad : (∑ y, (c w * simple F w y - d v * simple G v y)^2) = 0 := by
    calc
      _ = (c w)^2 * (∑ y, simple F w y * simple F w y) +
          (d v)^2 * (∑ y, simple G v y * simple G v y) -
          2*c w*d v * dot w v := by
        unfold dot;rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_sub_distrib]
        apply sum_congr rfl;intro y _;ring
      _ = 0 := by
        rw [norm F hf,norm G hg]
        nlinarith only [congrArg (fun x => c w*x) c1,congrArg (fun x => d v*x) d1]
  refine ⟨v,dv,?_⟩
  intro y
  have l := single_le_sum (f:=fun x => (c w * simple F w x - d v * simple G v x)^2)
    (fun i _ => sq_nonneg _) (mem_univ y)
  rw [quad] at l
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm l (sq_nonneg _)))
#print axioms matchTerms


def terms (F : Frame I) (c : V I) : Set (V I) :=
  {v | ∃ w, c w ≠ 0 ∧ (fun z => c w * simple F w z) = v}
theorem sameTerms (F G : Frame I) (c d : V I) (hf : orth F) (hg : orth G)
    (mc : mono c) (md : mono d) (eq : rot F c = rot G d)
    (δ : I → ℝ) (e : eigen (rot F c) F δ) (nz : ∀ i, δ i ≠ 0) :
    terms F c = terms G d := by
  obtain ⟨ε,ev⟩ := eigenRot G hg d md
  have nz' : ∀ i, ε i ≠ 0 := by
    intro i zero
    have z : ∀ a k, D (rot G d) i a k=0 := by
      intro a k
      have ea := ev i a 0
      have eb := ev i a 1
      simp only [zero,zero_mul,Fin.sum_univ_two] at ea eb
      have u := hg i 0 0
      have v := hg i 1 1
      have w := hg i 0 1
      simp only [Fin.sum_univ_two,if_true,if_pos rfl,if_neg (show (0:B) ≠ 1 by decide)] at u v w
      let x := D (rot G d) i a 0
      let y := D (rot G d) i a 1
      have det : G i 0 0 * G i 1 1 - G i 1 0 * G i 0 1 ≠ 0 := by
        intro h
        have e1 := congrArg (fun z => z^2) h
        have e2 := congrArg (fun z => z^2) w
        have e3 := congrArg (fun z => z * (G i 1 0 * G i 1 0 + G i 1 1 * G i 1 1)) u
        dsimp only at e1 e2 e3;linarith only [e1,e2,e3,v]
      apply mul_left_cancel₀ det
      fin_cases k
      · change _ * x = _
        have h1 := congrArg (fun z => G i 1 1 * z) ea
        have h2 := congrArg (fun z => G i 0 1 * z) eb
        unfold x; dsimp only at h1 h2; linarith only [h1,h2]
      · change _ * y = _
        have h1 := congrArg (fun z => G i 1 0 * z) ea
        have h2 := congrArg (fun z => G i 0 0 * z) eb
        unfold y; dsimp only at h1 h2; linarith only [h1,h2]
    rw [←eq] at z
    have fz : ∀ a, F i 0 a = 0 := by
      intro a
      have h := e i a 0
      simp only [z,zero_mul,sum_const_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (nz i) (by simp [signB]))
    have h := hf i 0 0
    simp [fz] at h
  ext v
  constructor
  · rintro ⟨w,n,rfl⟩
    obtain ⟨u,nu,h⟩ := matchTerms F G c d hf hg mc md eq δ e nz w n
    exact ⟨u,nu,funext fun z => (h z).symm⟩
  rintro ⟨w,n,rfl⟩
  obtain ⟨u,nu,h⟩ := matchTerms G F d c hg hf md mc eq.symm ε ev nz' w n
  exact ⟨u,nu,funext fun z => (h z).symm⟩
#print axioms sameTerms

