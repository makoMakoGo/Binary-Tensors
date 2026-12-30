import Plane
open Aff Binary Plane Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
namespace Family
variable {X I : Type} [Fintype X] [Fintype I]
def tensors (X : Type) (D : Finset I) (n : ℕ) : Set (Jac.V D) :=
  {T | ∃ (R : Finset X) (u : X → I → V) (w : X → ℝ),
    R.Nonempty ∧ R.card ≤ n ∧ (∀ x i, u x i ≠ 0) ∧
    (∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∀ j : I, ∃ i ∈ D, i ≠ j ∧ u x i ⬝ᵥ u y i = 0) ∧
    ∀ z, T z = ∑ r : ↥R, w r * ∏ i : ↥D, u r i (z i)}
theorem encode (D : Finset I) (n : ℕ) : tensors X D n ⊆ W X D n := by
  rintro T ⟨R,u,w,hr,hc,nu,ho,hT⟩
  have : Nonempty X := hr.to_subtype.map Subtype.val
  choose s b a hs ha he using fun x i => splitV (u x i) (nu x i)
  let rep := fun x i => Function.invFun (fun y => s y i) (s x i)
  have back : ∀ x i, s (rep x i) i = s x i :=
    fun x i => Function.invFun_eq (f:=fun y => s y i) (Set.mem_range_self x)
  let c : Code X I := (R,rep,b)
  have hh : (tab c).Two R D := by
    intro x hx y hy ne j
    obtain ⟨i,hi,hji,e⟩ := ho x hx y hy ne j
    rw [he,he y] at e
    obtain ⟨se,be⟩ := same (hs x i) (hs y i) (ha x i) (ha y i) e
    refine ⟨i,hi,hji,?_,be⟩
    change (i,rep x i) = (i,rep y i)
    simp only [rep,se]
  apply sub
  apply Set.mem_iUnion.mpr
  refine ⟨⟨c,hr,hc,hh⟩,?_⟩
  change T ∈ (tab c).locus R D hh
  rw [Tab.locus,Jac.Frames.full]
  apply sub
  let par : E (↥R ⊕ ↥((tab c).M R D)) := Sum.elim
    (fun r => w r * ∏ i : ↥D, a r i) (fun p => s p.val.2 p.val.1)
  refine ⟨par,?_⟩
  funext z
  rw [hT]
  simp only [run,Jac.Frames.chart,map_sum,map_mul,map_prod,map_add,MvPolynomial.eval_C,
    MvPolynomial.eval_X,par,Sum.elim_inl,Sum.elim_inr]
  apply sum_congr rfl; intro r _
  rw [mul_assoc,←prod_mul_distrib]
  congr 1
  apply prod_congr rfl;intro i _
  change a r i * axis (b r i) (s (rep r i) i) (z i) = _
  rw [back,he]; rfl

theorem decode (D : Finset I) (n : ℕ) : W X D n ⊆ zcl (tensors X D n) := by
  apply absorb
  intro T hT
  obtain ⟨⟨c,hr,hc,h⟩,ht⟩ := Set.mem_iUnion.mp hT
  change T ∈ (tab c).locus c.1 D h at ht
  rw [Tab.locus,Jac.Frames.full] at ht
  suffices Set.range (run ((tab c).frames c.1 D h).chart) ⊆ tensors X D n from mono this ht
  rintro _ ⟨p,rfl⟩
  let slope := fun k : I × X => if hk : k ∈ (tab c).M c.1 D then p (.inr ⟨k,hk⟩) else 0
  let u := fun x j => axis ((tab c).b x j) (slope ((tab c).a x j))
  let w := fun x => if hx : x ∈ c.1 then p (.inl ⟨x,hx⟩) else 0
  refine ⟨c.1,u,w,hr,hc,fun _ _ => nonzero _ _,?_,?_⟩
  · intro x hx y hy ne j
    obtain ⟨i,hi,nji,e,b⟩ := h x hx y hy ne j
    refine ⟨i,hi,nji,?_⟩
    unfold u;rw [e]; exact perp _ b
  intro z
  simp only [run,Jac.Frames.chart,map_sum,map_mul,map_prod,map_add,MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  apply sum_congr rfl;intro r _
  rw [show w r = p (.inl r) from dite_eq_left r.property]
  congr 1
  apply prod_congr rfl; intro i _
  unfold u slope
  rw [dite_eq_left ((tab c).mem _ _ r.2 i.2)]
  rfl

theorem identification (D : Finset I) (n : ℕ) : zcl (tensors X D n) = W X D n :=
  Set.Subset.antisymm (absorb (encode D n)) (decode D n)
theorem binaryDimension (m n : ℕ) (hm : 2 ≤ m) (hn : n=2^m ∨ n+1=2^m) :
    dimEq (zcl (tensors (Words m) (Dm m) n)) (n+(m+1)) := by
  rw [identification]
  exact dimensions m n hm hn
#print axioms identification
#print axioms binaryDimension
