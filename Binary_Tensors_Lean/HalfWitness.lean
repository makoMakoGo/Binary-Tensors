import MaskedGram
import Outside

open Finset Gram Jac
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000

namespace Witness
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The word u avoids j and has at least two ones. The second summand
uses both axes in mode j. -/
def next (j : I) (u : W I) := Function.update u j (1:B)
def point (j : I) (u : W I) : V I :=
  fun v => (if v=Outside.x then 1 else 0) + (if v=u then 1 else 0) + (if v=next j u then 1 else 0)

variable (j : I) (u : W I)
theorem sparse (f : W I → ℝ) :
    (∑ v, point j u v * f v) = f Outside.x + f u + f (next j u) := by
  simp [point,add_mul,ite_mul,sum_add_distrib]

theorem split (zero : u j=0) : point j u = tensor (Outside.left (I:=I)) +
    tensor (fun i b => if i=j ∨ b=u i then 1 else 0) := by
  funext v
  have e : (∀ i ∈ (@univ I _), v i=0) ↔ v=Outside.x := by simp [Outside.x,funext_iff]
  have f : (∀ i ∈ (@univ I _), i=j ∨ v i=u i) ↔ v=u ∨ v=next j u := by
    constructor
    · intro h
      by_cases a : v j=u j
      · left; funext i;by_cases n : i=j
        · subst i; exact a
        exact (h i (mem_univ i)).resolve_left n
      right;funext i; by_cases n : i=j
      · subst i
        rw [zero] at a
        simp only [next, Function.update_self]
        generalize v j = b at a ⊢
        fin_cases b <;> simp_all
      simpa [next,n] using (h i (mem_univ i)).resolve_left n
    rintro (rfl|rfl) i _
    · exact Or.inr rfl
    by_cases n : i=j <;> simp [next,n]
  simp only [point,Pi.add_apply,tensor,Outside.left,prod_boole,e,f]
  by_cases v1 : v=u
  · subst v; simp [show u ≠ next j u from fun g => by have := congrFun g j; simp [next,zero] at this]
  simp [v1]

theorem separate (zero : u j=0) (two : ∀ i, ∃ k, k ≠ i ∧ u k=1)
    (S : Finset I) (hj : j ∈ S) :
    point j u ∉ Aff.zcl {t : V I | supported S t} := by
  let T := point j u
  let x : W I := Outside.x
  let z := next j u
  obtain ⟨k,nk,hk⟩ := two j
  have ux : u ≠ x := fun e => by have := congrFun e k; simp [x,Outside.x,hk] at this
  have zx : z ≠ x := fun e => by have := congrFun e j; simp [z,next,x,Outside.x] at this
  have zu : z ≠ u := fun e => by have := congrFun e j; simp [z,next,zero] at this
  have tx : T x = 1 := by change point j u Outside.x = 1; simp [point,←show x = Outside.x from rfl,←show z=next j u from rfl,Ne.symm ux,Ne.symm zx]
  have tu : T u = 1 := by
    change ((if u=x then (1:ℝ) else 0) + (if u=u then 1 else 0) + (if u=z then 1 else 0)) = 1
    simp [ux,Ne.symm zu]
  have tz : T z = 1 := by
    change ((if z=x then (1:ℝ) else 0) + (if z=u then 1 else 0) + (if z=z then 1 else 0)) = 1
    simp [zx,zu]
  have zj : z j=1 := by simp [z,next]
  have zz (i : I) (ni : i ≠ j) : z i=u i := by simp [z,next,ni]
  have xz (i : I) : x i=0 := rfl
  have miss (i : I) : T (Function.update x i 1) = 0 := by
    obtain ⟨l,nl,hl⟩ := two i
    have lj : l ≠ j := by intro e; rw [e,zero] at hl; cases hl
    have a : Function.update x i (1:B) ≠ x := by intro e; have := congrFun e i; simp [xz] at this
    have b : Function.update x i (1:B) ≠ u := by intro e; have := congrFun e l; simp [nl,hl,xz] at this
    have c : Function.update x i (1:B) ≠ z := by intro e; have := congrFun e l; simp [nl,zz l lj,hl,xz] at this
    unfold T point
    change ((if Function.update x i 1=x then (1:ℝ) else 0) + (if Function.update x i 1=u then 1 else 0) + (if Function.update x i 1=z then 1 else 0)) = 0
    simp [a,b,c]
  have entry (i : I) (a b : B) : A T i a b =
      (if x i=a then T (Function.update x i b) else 0) +
      (if u i=a then T (Function.update u i b) else 0) +
      (if z i=a then T (Function.update z i b) else 0) := by
    convert sparse j u (fun v => if v i=a then T (Function.update v i b) else 0) using 1
    unfold A; apply sum_congr rfl; intro v _
    by_cases h : v i=a <;> simp [h,T]
  have diag (i : I) (a : B) : A T i a a =
      (if x i=a then (1:ℝ) else 0) + (if u i=a then 1 else 0) + (if z i=a then 1 else 0) := by
    have r (v : W I) (hv : T v = 1) :
        (if v i=a then T (Function.update v i a) else 0) = (if v i=a then 1 else 0) := by
      split
      · rename_i h; rw [←h,Function.update_eq_self,hv]
      rfl
    rw [entry,r x tx,r u tu,r z tz]
  have nz (i : I) (hi : i ≠ j) : D T i 0 0 ≠ 0 := by
    unfold D; rw [diag,diag,zz i hi,xz]
    generalize u i=b; fin_cases b <;> norm_num
  have off (i : I) (hi : i ≠ j) (h : u i=1) : D T i 0 1=0 := by
    simp [D,entry,zz i hi,h,xz,miss]
  have last : D T j 1 0=2 := by
    have up : Function.update z j 0=u := by simp [z,next,←zero]
    simp [D,entry,xz,zero,zj,up,tu]
  intro ht
  let w := Function.update x j (1:B)
  let f := fun v : W I => ∏ i, factor S T i (w i) (v i)
  have vanish (v : W I) (hv : v k=1) : f v=0 := by
    apply prod_eq_zero (mem_univ k)
    by_cases a : k ∈ S <;> simp [factor,a,hv,w,nk,xz,off k nk hk]
  have value : applyOn S T w = f x := by
    change (∑ v, f v * point j u v) = _
    simp_rw [mul_comm (f _)]
    change (∑ v, point j u v * f v) = _
    rw [sparse]
    change f x + f u + f z = _
    rw [vanish u hk,vanish z ((zz k nk).trans hk),add_zero,add_zero]
  have minor : T x * applyOn S T w - T w * applyOn S T x = 0 := minorOn ht x w
  have tw : T w=0 := miss j
  rw [tx,tw,one_mul,zero_mul,sub_zero,value] at minor
  apply (show f x ≠ 0 from ?_) minor
  apply prod_ne_zero_iff.mpr
  intro i _
  by_cases hi : i=j
  · subst i; simp [factor,hj,w,xz,last]
  by_cases a : i ∈ S <;> simp [factor,a,w,hi,xz,nz i hi]
#print axioms separate
end Witness
