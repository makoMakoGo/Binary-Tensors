import Applications
import Outside
open Binary Finset Aff Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
namespace Family
variable {m : ℕ}
def bit2 (b : Bool) : Fin 2 := if b then 1 else 0
def unit (s : ℝ) (a b : Fin 2) := axis (decide (a=1)) s b / Real.sqrt (1+s*s)
theorem norm (s : ℝ) (a b : Fin 2) :
    (∑ i, unit s a i * unit s b i) = if a=b then 1 else 0 := by
  have p : 0 < 1+s*s := by nlinarith
  have n := (Real.sqrt_pos.mpr p).ne'
  fin_cases a <;> fin_cases b <;>
    simp [unit,axis,Tab.xaxis,Tab.vaxis,Fin.sum_univ_two] <;>
    field_simp; nlinarith [Real.sq_sqrt p.le]
theorem restore (s : ℝ) (b : Bool) (i : Fin 2) :
    axis b s i = Real.sqrt (1+s*s) * unit s (bit2 b) i := by
  have n := (Real.sqrt_pos.mpr (show 0 < 1+s*s by nlinarith)).ne'
  rw [unit,mul_div_cancel₀ _ n]
  cases b <;> simp [bit2]
def bits (y : ↥(allR m)) : Gram.W (Dm m) :=
  fun i => bit2 (Sharp.bit (I:=Fin m) y i)
theorem bitsParity (hm : 2 ≤ m) (y z : ↥(allR m)) : Gram.parity (bits y) = Gram.parity (bits z) := by
  let t := tab (parityCode (allR m))
  have val : ∀ r : ↥(allR m), Gram.parity (bits r) = (t.parity (Dm m) r : ℝ) := by
    intro r
    unfold Gram.parity Tab.parity
    rw [Int.cast_prod,←prod_attach (Dm m)]
    apply prod_congr rfl; intro i _
    change Gram.signB (bit2 (t.b r i)) = ((t.sgn r i : ℤ) : ℝ)
    unfold Tab.sgn
    cases t.b r i <;> simp [bit2,Gram.signB]
  have h := t.sameParity _ _ (ok m) ⟨_,noneMem m⟩
    (by rw [dimColumns,Nat.add_sub_cancel,size];omega) y y.2 z z.2
  rw [val,val,h]
theorem topParity (hm : 2 ≤ m) {T : Jac.V (Dm m)} (ht : T ∈ top m) : Gram.closure T := by
  let t := tab (parityCode (allR m))
  let F := t.frames _ _ (ok m)
  unfold top Tab.locus at ht
  rw [Jac.Frames.full] at ht
  intro q hq
  apply ht
  rintro _ ⟨p,rfl⟩
  apply hq
  let base : ↥(allR m) := ⟨∅,total m ∅⟩
  let s := fun i : ↥(Dm m) => p (.inr (F.label base i))
  let B := fun i : ↥(Dm m) => unit (s i)
  let a := fun r : ↥(allR m) => p (.inl r) * ∏ i, Real.sqrt (1+s i*s i)
  let c := fun w => ∑ r, if bits r = w then a r else 0
  refine ⟨B,c,fun i j k => norm _ _ _,⟨Gram.parity (bits base),?_⟩,?_⟩
  · intro w hw
    by_contra b;apply hw;apply sum_eq_zero;intro i _
    exact if_neg (fun e : bits i = w => b (by rw [←e];exact bitsParity hm i base))
  funext z
  simp only [Gram.rot,Gram.simple,c,sum_mul,run,Jac.Frames.chart,map_sum,map_prod,map_mul,
    map_add,MvPolynomial.eval_C,MvPolynomial.eval_X]
  rw [sum_comm]
  apply sum_congr rfl;intro r _
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,a]
  rw [mul_assoc,←prod_mul_distrib]
  congr 1
  apply prod_congr rfl;intro i _
  exact (restore (s i) (Sharp.bit (I:=Fin m) r i) (z i)).symm
#print axioms topParity
