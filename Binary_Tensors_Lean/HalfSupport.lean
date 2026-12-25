import HalfFamily
import HalfWitness

open Binary Aff Finset Plane Gram
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000

namespace Family
variable {m : ℕ}

/-- Deleting the fixed zero bit preserves parity. The freely varying
coordinate may then be expanded in either of its two coordinate axes. -/
def rowWord (j : ↥(Dm m)) (r : ↥(halfRows j)) : Gram.W ↥(Dm m) :=
  bits ⟨r.val,total m _⟩

theorem fixedZero (j : ↥(Dm m)) (r : ↥(halfRows j)) : rowWord j r j = 0 := by
  change bit2 (Sharp.bit r.val j.val) = 0
  rw [(mem_filter.mp r.property).2]; rfl

theorem erasedParity (hm : 2 ≤ m) (j : ↥(Dm m)) (r : ↥(halfRows j)) (b : B) :
    parityOn (univ.erase j) (Function.update (rowWord j r) j b) =
      parity (bits (m:=m) ⟨∅,total m ∅⟩) := by
  have h : parity (rowWord j r) = parity (bits (m:=m) ⟨∅,total m ∅⟩) :=
    bitsParity hm _ _
  rw [←h]
  unfold parityOn parity
  rw [←mul_prod_erase _ (fun i => signB (rowWord j r i)) (mem_univ j),fixedZero]
  rw [show signB 0 = 1 from rfl,one_mul]
  apply prod_congr rfl; intro i hi
  rw [Function.update_of_ne (mem_erase.mp hi).1]

theorem halfSupport (hm : 2 ≤ m) (j : ↥(Dm m)) :
    half j ⊆ zcl {T | supported (univ.erase j) T} := by
  let t := tab (halfCode j)
  let F := t.frames _ _ (halfTwo j)
  rw [half,Tab.locus,Jac.Frames.full]
  apply Aff.mono
  rintro _ ⟨p,rfl⟩
  let base : ↥(halfRows j) := ⟨∅,halfZero j⟩
  let s := fun i : ↥(Dm m) => if i=j then 0 else p (.inr (F.label base i))
  let Bf : Frame ↥(Dm m) := fun i => unit (s i)
  let normFactor := ∏ i ∈ univ.erase j, Real.sqrt (1+s i*s i)
  let weight := fun r : ↥(halfRows j) => p (.inl r) * normFactor
  let slope := fun r : ↥(halfRows j) => p (.inr (F.label r j))
  let w := fun r b => Function.update (rowWord j r) j b
  let c := fun u => ∑ r, ((if w r 0 = u then weight r else 0) +
                           (if w r 1 = u then weight r * slope r else 0))
  refine ⟨Bf,c,fun _ _ _ => norm _ _ _,⟨parity (bits (m:=m) ⟨∅,total m ∅⟩),?_⟩,?_⟩
  · intro u hu
    by_contra bad
    apply hu; apply sum_eq_zero; intro r _
    have ne : ∀ b, w r b ≠ u := fun b eq => bad (eq ▸ erasedParity hm j r b)
    rw [if_neg (ne 0),if_neg (ne 1),add_zero]
  funext z
  simp only [rot,c,sum_mul,run,Jac.Frames.chart,map_sum,map_prod,map_mul,map_add,
    MvPolynomial.eval_C,MvPolynomial.eval_X]
  rw [sum_comm]
  apply sum_congr rfl; intro r _
  simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  let rest := ∏ i ∈ univ.erase j, Bf i (rowWord j r i) (z i)
  have single (b : B) : simple Bf (w r b) z = (if b=z j then 1 else 0)*rest := by
    unfold simple rest
    rw [←mul_prod_erase _ _ (mem_univ j)]
    congr 1
    · simp only [w,Function.update_self,Bf,s,if_pos rfl]
      generalize z j = v
      fin_cases b <;> fin_cases v <;> norm_num [unit,axis,Tab.xaxis,Tab.vaxis]
    apply prod_congr rfl; intro i hi
    simp only [w,Function.update_of_ne (mem_erase.mp hi).1]
  let v := fun i : ↥(Dm m) =>
    F.x r i (z i) + p (.inr (F.label r i)) * F.v r i (z i)
  have other : (∏ i ∈ univ.erase j, v i) = normFactor * rest := by
    unfold normFactor rest
    rw [←prod_mul_distrib]
    apply prod_congr rfl;intro i hi
    have ij := (mem_erase.mp hi).1
    have lab : F.label r i = F.label base i := by
      apply Subtype.ext
      have val : i.val ≠ j.val := fun e => ij (Subtype.ext e)
      simp [F,t,Tab.frames,tab,halfCode,val]
    have eq : p (.inr (F.label r i)) = s i := by rw [lab];simp [s,ij]
    unfold v; rw [eq]
    exact restore (s i) (Sharp.bit r.val i.val) (z i)
  change _ = p (.inl r) * (∏ i, v i)
  rw [single,single,←mul_prod_erase _ v (mem_univ j),other]
  have val : v j = Tab.xaxis false (z j) + slope r * Tab.vaxis false (z j) := by
    change Tab.xaxis (Sharp.bit r.val j.val) (z j) + slope r * Tab.vaxis (Sharp.bit r.val j.val) (z j) = _
    rw [(mem_filter.mp r.property).2]
  rw [val]; unfold weight
  generalize z j = k
  fin_cases k <;> simp [Tab.xaxis,Tab.vaxis] <;> ring

theorem witnessIn (j : ↥(Dm m)) (r : ↥(halfRows j)) (ne : r.val ≠ ∅) :
    Witness.point j (rowWord j r) ∈ half j := by
  let t := tab (halfCode j)
  let x : ↥(halfRows j) := ⟨∅,halfZero j⟩
  let p : E (↥(halfRows j) ⊕ ↥(t.M (halfRows j) (Dm m))) := Sum.elim
    (fun v => (if x=v then 1 else 0) + (if r=v then 1 else 0))
    (fun a => if a.val.1=j.val ∧ a.val.2=r.val then 1 else 0)
  rw [half,Tab.locus,Jac.Frames.full]
  apply sub
  refine ⟨p,?_⟩
  rw [Witness.split j _ (fixedZero j r)]
  funext z
  simp only [run,Jac.Frames.chart,map_sum,map_mul,map_add,map_prod,MvPolynomial.eval_C,
    MvPolynomial.eval_X,p,Sum.elim_inl,Sum.elim_inr,add_mul,ite_mul,one_mul,zero_mul,
    sum_add_distrib,sum_ite_eq,mem_univ,if_true,Pi.add_apply,Jac.tensor]
  congr 1
  · apply prod_congr rfl; intro i _
    have bz : Sharp.bit (∅ : Words m) i.val = false := by cases i.val <;> simp [Sharp.bit]
    simp [Tab.frames,tab,halfCode,x,bz,Ne.symm ne,Outside.left]
    generalize z i = a; fin_cases a <;> simp [Tab.xaxis]
  apply prod_congr rfl; intro i _
  by_cases ij : i=j
  · subst i
    have hh : Sharp.bit r.val j.val = false := (mem_filter.mp r.property).2
    simp [Tab.frames,tab,halfCode,hh]
    generalize z j = a; fin_cases a <;> simp [Tab.xaxis,Tab.vaxis]
  have nv : i.val ≠ j.val := fun e => ij (Subtype.ext e)
  simp [Tab.frames,tab,halfCode,ij,nv,rowWord,bits]
  generalize z i = a
  cases Sharp.bit r.val i.val <;> fin_cases a <;> simp [Tab.xaxis,bit2]

theorem halfOutside (hm : 2 ≤ m) (j : ↥(Dm m)) (S : Finset ↥(Dm m)) (hj : j ∈ S) :
    ¬ half j ⊆ zcl {T | supported S T} := by
  have two : 1 < (halfRows j).card := by
    rw [halfSize hm]
    exact Nat.one_lt_two_pow (by omega)
  obtain ⟨a,ha,b,hb,n⟩ := one_lt_card.mp two
  obtain ⟨r,hr,ne⟩ : ∃ r ∈ halfRows j, r ≠ ∅ := by
    by_cases e : a=∅
    · exact ⟨b,hb,by rw [←e]; exact Ne.symm n⟩
    exact ⟨a,ha,e⟩
  let v : ↥(halfRows j) := ⟨r,hr⟩
  have many : ∀ i, ∃ k, k ≠ i ∧ rowWord j v k=1 := by
    intro i
    obtain ⟨k,hk,kn,_,d⟩ := halfTwo j _ hr _ (halfZero j) ne i.val
    have bz : Sharp.bit (∅ : Words m) k = false := by cases k <;> simp [Sharp.bit]
    change Sharp.bit r k ≠ Sharp.bit ∅ k at d
    refine ⟨⟨k,hk⟩,fun e => kn (congrArg Subtype.val e),?_⟩
    change bit2 (Sharp.bit r k) = 1
    rw [bz] at d
    cases e : Sharp.bit r k <;> simp [bit2,e] at *
  exact fun h => Witness.separate j _ (fixedZero j v) many S hj (h (witnessIn j v ne))

#print axioms halfSupport
#print axioms halfOutside
end Family
