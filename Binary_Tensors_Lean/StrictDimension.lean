import Components
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Inductions

open MvPolynomial
open scoped Classical
noncomputable section

namespace Aff
variable {ι κ : Type} {S T : Set (E ι)} {n : ℕ}

/-- An independent family on a closed subset can be extended by a separating
polynomial on any irreducible strict superset. -/
theorem adjoinFree {g : κ → P ι} (hg : free S g) (inc : S ⊆ T)
    (pr : primeSet T) {f : P ι} (hs : van S f) (ht : ¬van T f) :
    free T (fun i : Option κ => i.elim f g) := by
  let e := optionEquivLeft ℝ κ
  let u : Option κ → P ι := fun i => i.elim f g
  have ev (p : P (Option κ)) (x : E ι) :
      eval (run u x) p = Polynomial.eval (eval x f) ((e p).map (eval (run g x))) := by
    have eq : run u x = fun i => i.elim (eval x f) (run g x) := by
      funext i; cases i <;> rfl
    rw [eq]; exact optionEquivLeft_elim_eval (R:=ℝ) (S₁:=κ) (run g x) (eval x f) p
  intro p hp
  apply e.injective
  rw [map_zero]
  have h : van T (aeval u p) := fun x hx => by rw [substEval]; exact hp x hx
  clear hp
  generalize hn : (e p).natDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have c : (e p).coeff 0 = 0 := by
      apply hg
      intro x hx
      have t := h x (inc hx)
      rw [substEval, ev, hs x hx, ←Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at t
      exact t
    by_cases b : n = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero (hn.trans b), c, map_zero]
    let q := e.symm (e p).divX
    have eq : e q = (e p).divX := e.apply_symm_apply _
    have factor : p = X none * q := by
      apply e.injective
      rw [map_mul, eq]
      change e p = optionEquivLeft ℝ κ (X none) * _
      simp only [optionEquivLeft_X_none]
      simpa only [c, map_zero, add_zero] using (Polynomial.X_mul_divX_add (e p)).symm
    have v : van T (aeval u q) := by
      rw [factor, map_mul, aeval_X] at h
      exact (pr.2 _ _ h).resolve_left ht
    have lt : (e q).natDegree < n := by
      rw [eq, Polynomial.natDegree_divX_eq_natDegree_tsub_one, hn]; omega
    have z := ih _ lt q v rfl
    rw [factor, map_mul, z, mul_zero]

theorem equalOfInclusion (cl : zcl S = S) (pr : primeSet T) (inc : S ⊆ T)
    (lo : lower S n) (hi : upper T n) : T = S := by
  refine Set.Subset.antisymm ?_ inc
  intro x hx
  rw [←cl]
  intro f hf
  by_contra ne
  obtain ⟨κ,inst,g,card,hg⟩ := lo
  have h := hi _ (adjoinFree hg inc pr hf (fun hv => ne (hv x hx)))
  rw [Fintype.card_option,card] at h
  omega

#print axioms equalOfInclusion
end Aff
