import Charts
open Finset Aff MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace Aff
variable {ι κ : Type}
theorem mono {S T : Set (E ι)} (h : S ⊆ T) : zcl S ⊆ zcl T :=
  fun _ hx p hp => hx p (fun x e => hp x (h e))
theorem absorb {S T : Set (E ι)} (h : S ⊆ zcl T) : zcl S ⊆ zcl T :=
  fun _ hx p hp => hx p (fun _ e => h e p hp)
theorem extend (f : κ → P ι) (q : P ι) (n : q ≠ 0) (T : Set (E κ))
    (h : ∀ y, eval y q ≠ 0 → run f y ∈ T) : zcl (Set.range (run f)) ⊆ zcl T := by
  apply absorb
  rintro _ ⟨x,rfl⟩ p hp
  have e : q * aeval f p = 0 := by
    apply MvPolynomial.funext; intro y
    rw [map_mul,substEval,map_zero]
    by_cases z : eval y q = 0
    · rw [z,zero_mul]
    rw [hp _ (h y z),mul_zero]
  rw [← substEval,(mul_eq_zero.mp e).resolve_left n,map_zero]
end Aff
namespace Jac.Frames
variable {R I A : Type} [Fintype R] [Fintype I] [DecidableEq I] [DecidableEq R] [Fintype A]
variable (F : Frames R I A)
def hom (z : I → Fin 2) : P (R ⊕ (A ⊕ A)) :=
  ∑ r, X (.inl r) * ∏ i, (X (.inr (.inl (F.label r i))) * C (F.x r i (z i)) +
                          X (.inr (.inr (F.label r i))) * C (F.v r i (z i)))
theorem full : zcl (Set.range (run F.hom)) = F.variety := by
  let q : P (R ⊕ (A ⊕ A)) := ∏ a : A, X (.inr (.inl a))
  have nz : q ≠ 0 := by
    intro e
    have v := congrArg (eval (fun _ => (1:ℝ))) e
    simp [q,map_prod] at v
  apply Set.Subset.antisymm
  · apply extend _ q nz
    intro y hy
    let c := fun a => y (.inr (.inl a))
    let b := fun a => y (.inr (.inr a))
    have ne : ∀ a, c a ≠ 0 := by
      simp only [q,map_prod,eval_X,prod_ne_zero_iff] at hy
      exact fun a => hy a (mem_univ _)
    refine ⟨Sum.elim (fun r => y (.inl r) * ∏ i, c (F.label r i)) (fun a => b a / c a),?_⟩
    funext z
    simp only [run,chart,hom,map_sum,map_prod,map_mul,map_add,eval_C,eval_X,Sum.elim_inl,Sum.elim_inr]
    apply sum_congr rfl; intro r _
    rw [mul_assoc,←prod_mul_distrib]
    congr 1
    apply prod_congr rfl;intro i _
    let a := F.label r i
    change c a * (_ + b a / c a * _) = c a * _ + b a * _
    rw [mul_add,←mul_assoc,mul_div_cancel₀ _ (ne a)]
  · apply mono
    rintro _ ⟨y,rfl⟩
    refine ⟨Sum.elim (fun r => y (.inl r)) (Sum.elim (fun _ => 1) (fun a => y (.inr a))),?_⟩
    funext z; simp [run,hom,chart,map_sum,map_prod]
#print axioms full
