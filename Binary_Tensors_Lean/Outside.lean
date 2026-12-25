import Unique
open Finset Gram Jac
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Outside
variable {I : Type} [Fintype I] [DecidableEq I]
def x : W I := fun _ => 0
def z : W I := fun _ => 1
def y (j : I) : W I := fun i => if i=j then 0 else 1
def w (j : I) : W I := Function.update x j 1
def T (j : I) : V I := fun u => (if u=x then 1 else 0)+(if u=y j then 1 else 0)+(if u=z then 1 else 0)

variable (j : I) (many : ∀ i : I, ∃ k, k ≠ i ∧ k ≠ j)
theorem sparse (f : W I → ℝ) : (∑ u, T j u * f u) = f x + f (y j) + f z := by
  simp [T,add_mul,ite_mul,sum_add_distrib]
include many
theorem ty : T j (y j)=1 := by
  obtain ⟨k,_,n⟩ := many j
  have a : y j ≠ x := fun e => by simpa [y,n,x] using congrFun e k
  have b : y j ≠ z := fun e => by simpa [y,z] using congrFun e j
  simp [T,a,b]
theorem tx : T j x=1 := by
  obtain ⟨k,_,n⟩ := many j
  have a : x ≠ y j := fun e => by simpa [y,n,x] using congrFun e k
  have b : (x : W I) ≠ z := fun e => by simpa [x,z] using congrFun e j
  simp [T,a,b]
theorem tz : T j z=1 := by
  have a : (z : W I) ≠ x := fun e => by simpa [x,z] using congrFun e j
  have b : z ≠ y j := fun e => by simpa [y,z] using congrFun e j
  simp [T,a,b]
theorem miss (i : I) : T j (Function.update x i 1)=0 := by
  obtain ⟨k,ni,nj⟩ := many i
  have a : Function.update x i 1 ≠ x := fun e => by simpa [x] using congrFun e i
  have b : Function.update x i 1 ≠ y j := fun e => by simpa [x,y,nj,ni] using congrFun e k
  have c : Function.update x i 1 ≠ z := fun e => by simpa [x,z,ni] using congrFun e k
  simp [T,a,b,c]
theorem delta (i : I) (n : i ≠ j) : D (T j) i 0 0 = -1 ∧ D (T j) i 0 1 = 0 := by
  have step : ∀ b, A (T j) i 0 b = T j (Function.update x i b) := by
    intro b
    unfold A
    simp_rw [show ∀ (p : Prop) [Decidable p] (a b : ℝ), (if p then a*b else 0) = a*(if p then b else 0) from by intros;split <;>simp]
    rw [sparse]
    simp [x,y,n,z]
  have az : A (T j) i 0 0 = 1 := by
    rw [step,show Function.update x i 0 = x by funext k;by_cases e:k=i <;> simp [Function.update_apply,x,e]]
    exact tx j many
  have ao : A (T j) i 1 1 = 2 := by
    unfold A
    simp_rw [show ∀ (p : Prop) [Decidable p] (a b : ℝ), (if p then a*b else 0) = a*(if p then b else 0) from by intros;split <;>simp]
    rw [sparse]
    have b : Function.update (y j) i 1 = y j := by
      funext k;by_cases e:k=i <;> simp [Function.update_apply,e,n,y]
    have c : Function.update z i 1 = z := by
      funext k;by_cases e:k=i <;> simp [Function.update_apply,e,z]
    rw [b,c,ty j many,tz j many];norm_num [x,y,n,z]
  unfold D
  rw [az,ao,step,miss j many];norm_num
theorem last : D (T j) j 1 0 = 2 := by
  have a : A (T j) j 1 0 = 1 := by
    unfold A
    simp_rw [show ∀ (p : Prop) [Decidable p] (a b : ℝ), (if p then a*b else 0) = a*(if p then b else 0) from by intros;split <;>simp]
    rw [sparse]
    have b : Function.update z j 0 = y j := by
      funext k;by_cases e:k=j <;> simp [Function.update_apply,e,y,z]
    rw [b,ty j many];simp [x,y,z]
  norm_num [D,a]
theorem notClosure : ¬closure (T j) := by
  intro h
  have m := closureMinor _ h x (w j)
  have tw : T j (w j)=0 := miss j many j
  rw [tw,tx j many,one_mul,zero_mul,sub_zero] at m
  let f := fun u : W I => ∏ i, D (T j) i (w j i) (u i)
  have vanish : ∀ u : W I, (∀ i, i ≠ j → u i = 1) → f u = 0 := by
    intro u hu
    obtain ⟨k,_,n⟩ := many j
    apply prod_eq_zero (mem_univ k)
    rw [show w j k=0 by simp [w,x,n],hu _ n,(delta j many k n).2]
  have ny := vanish (y j) (by intro i n;simp [y,n])
  have nz := vanish z (by intro _ _;rfl)
  have a : applyK (T j) (w j) = f x := by
    change ∑ u, f u * T j u = _
    simp_rw [mul_comm (f _)];rw [sparse,ny,nz];simp
  rw [a] at m
  apply (show f x ≠ 0 from ?_) m
  apply prod_ne_zero_iff.mpr
  intro i _
  by_cases n : i=j
  · subst i; rw [show w j j=1 by simp [w], show x j=0 from rfl,last j many];norm_num
  rw [show w j i=0 by simp [w,x,n],show x i=0 from rfl,(delta j many i n).1];norm_num

#print axioms notClosure


def left (i : I) (p : B) : ℝ := if p=0 then 1 else 0
def right (j i : I) (p : B) : ℝ := if i=j ∨ p=1 then 1 else 0
theorem twoTerms : T j = tensor (left (I:=I)) + tensor (right j) ∧
    ∀ i : I, ∃ k, k ≠ i ∧ left k ⬝ᵥ right j k = 0 := by
  refine ⟨?_,?_⟩
  · funext u
    have e : (∀ i ∈ (@univ I _), u i=0) ↔ u=x := by simp [x,funext_iff]
    have f : (∀ i ∈ (@univ I _), i=j ∨ u i=1) ↔ u=y j ∨ u=z := by
      constructor
      · intro h
        by_cases a : u j=0
        · left; funext i;by_cases n : i=j
          · subst i; simp [y,a]
          simp [y,n,(h i (mem_univ i)).resolve_left n]
        right;funext i; by_cases n : i=j
        · subst i; change u j=1;omega
        exact (h i (mem_univ i)).resolve_left n
      rintro (rfl|rfl) i _
      · by_cases n : i=j <;> simp [y,n]
      exact Or.inr rfl
    have yz : y j ≠ z := fun eq => by simpa [y,z] using congrFun eq j
    simp only [T,Pi.add_apply,tensor,left,right,prod_boole,e,f]
    by_cases v : u=y j
    · subst u; simp [yz]
    simp [v]
  intro i
  obtain ⟨k,n,m⟩ := many i
  exact ⟨k,n,by simp [dotProduct,Fin.sum_univ_two,left,right,m]⟩
#print axioms twoTerms

