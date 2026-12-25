import Gram
import Geometry

open Finset Jac
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000

namespace Gram
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The sign of a word on the modes in S. -/
def parityOn (S : Finset I) (w : W I) : ℝ := ∏ i ∈ S, signB (w i)
def supported (S : Finset I) (T : V I) :=
  ∃ F c, orth F ∧ (∃ s, ∀ w, c w ≠ 0 → parityOn S w = s) ∧ rot F c = T

def factor {K : Type} [CommRing K] (S : Finset I) (T : W I → K) (i : I) (a b : B) :=
  if i ∈ S then D T i a b else if a=b then 1 else 0

def applyOn {K : Type} [CommRing K] (S : Finset I) (T : W I → K) (z : W I) :=
  ∑ w, (∏ i, factor S T i (z i) (w i)) * T w

omit [Fintype I] in
theorem sameOn {S : Finset I} {u v : W I} {j : I} (hj : j ∈ S)
    (h : parityOn S u = parityOn S v) (eq : ∀ k, k ≠ j → u k = v k) : u=v := by
  have e : ∏ i ∈ S.erase j, signB (u i) = ∏ i ∈ S.erase j, signB (v i) :=
    prod_congr rfl fun i hi => by rw [eq i (mem_erase.mp hi).1]
  have nz : (∏ i ∈ S.erase j, signB (v i)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _; unfold signB; split <;> simp
  unfold parityOn at h
  rw [←mul_prod_erase _ _ hj, ←mul_prod_erase S (fun i => signB (v i)) hj,e] at h
  have q := mul_right_cancel₀ nz h
  funext i
  by_cases a : i=j
  · subst i
    generalize u j = x at q ⊢
    generalize v j = y at q ⊢
    fin_cases x <;> fin_cases y <;> norm_num [signB] at q ⊢
  exact eq _ a

theorem scalarOn {S : Finset I} {T : V I} (h : supported S T) :
    ∃ l : ℝ, ∀ z, applyOn S T z = l * T z := by
  obtain ⟨F,c,hf,⟨s,hs⟩,rfl⟩ := h
  refine ⟨(∏ i ∈ S, gap c i)*s,?_⟩
  intro z
  unfold applyOn
  conv_lhs => arg 2; ext w; rhs; unfold rot
  simp_rw [mul_sum]
  rw [sum_comm]
  conv_rhs => unfold rot
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  by_cases cu : c u = 0
  · simp [cu]
  have e : (∑ w, (∏ i, factor S (rot F c) i (z i) (w i)) * simple F u w) =
      ((∏ i ∈ S, gap c i)*parityOn S u)*simple F u z := by
    unfold simple parityOn
    simp_rw [←prod_mul_distrib]
    rw [←Fintype.prod_sum (κ:=fun _ : I => B)
      (fun i b => factor S (rot F c) i (z i) b * F i (u i) b)]
    rw [←Fintype.prod_ite_mem S (fun i => gap c i * signB (u i)), ←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp only [factor,if_pos hi]
      exact eigenRotAt F hf c i (fun a b ha hb => sameOn hi ((hs a ha).trans
        (hs b hb).symm)) _ _
    simp [factor,hi]
  rw [←hs u cu]
  conv_lhs => arg 2; ext w; rw [mul_left_comm _ (c u)]
  rw [←mul_sum,e]; ring

theorem minorOn {S : Finset I} {T : V I}
    (h : T ∈ Aff.zcl {t : V I | supported S t}) (u v : W I) :
    T u * applyOn S T v - T v * applyOn S T u = 0 := by
  let Z : W I → MvPolynomial (W I) ℝ := MvPolynomial.X
  let f := Z u * applyOn S Z v - Z v * applyOn S Z u
  have spec : ∀ x : V I, MvPolynomial.eval x f =
      x u * applyOn S x v - x v * applyOn S x u := by
    intro x
    simp only [f,Z,applyOn,factor,A,D,map_sub,map_add,map_mul,map_sum,map_prod,map_ofNat,
      apply_ite (MvPolynomial.eval x),map_zero,map_one,MvPolynomial.eval_X]
  rw [←spec]
  apply h
  intro x hx
  obtain ⟨l,hl⟩ := scalarOn (S:=S) (T:=x) hx
  rw [spec,hl,hl]; ring

#print axioms minorOn
end Gram
