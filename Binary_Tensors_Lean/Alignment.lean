import Common
open Binary Finset Aff Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
namespace Family
variable {m : ℕ}
def vec (b : Bool) (p q : ℝ) (i : Fin 2) := p * Tab.xaxis b i + q * Tab.vaxis b i
def rotX (e : Bool) (s : ℝ) := if e then -s else 1
def rotY (e : Bool) (s : ℝ) := if e then 1 else s
def eps (e b : Bool) : ℝ := if e && b then -1 else 1
theorem swap (e b : Bool) (s : ℝ) (i : Fin 2) :
    axis (flipB e b) s i = eps e b * vec b (rotX e s) (rotY e s) i := by
  cases e <;> cases b <;> fin_cases i <;>
    simp [eps,axis,vec,flipB,rotX,rotY,Tab.xaxis,Tab.vaxis]
def evalEven (w : ↥(allR m) → ℝ) (p q : Modes m → ℝ) : Jac.V (Dm m) :=
  fun z => ∑ y : ↥(allR m), w y *
    ∏ j : ↥(Dm m), vec (Sharp.bit (I:=Fin m) y j) (p j) (q j) (z j)
theorem evenMem (w : ↥(allR m) → ℝ) (p q : Modes m → ℝ) : evalEven w p q ∈ top m := by
  apply sub
  refine ⟨Sum.elim w (Sum.elim (fun a => p a.val.1) (fun a => q a.val.1)),?_⟩
  funext z
  simp only [run,Jac.Frames.hom,map_sum,map_prod,map_mul,map_add,MvPolynomial.eval_C,
    MvPolynomial.eval_X,Sum.elim_inl,Sum.elim_inr]
  rfl
theorem long (c : Code (Words m) (Modes m)) (h : (tab c).Two c.1 (Dm m))
    (hr : c.1.Nonempty) (big : 2^m < c.1.card + m) (hm : 2 ≤ m) :
    (tab c).locus c.1 (Dm m) h ⊆ top m := by
  obtain ⟨e,hb⟩ := reindex c h hr big hm
  obtain ⟨x,hx⟩ := hr
  have ha := (tab c).alignment _ _ h (by rw [dimColumns,Nat.add_sub_cancel];exact big)
  rw [Tab.locus,Jac.Frames.full]
  apply absorb
  rintro _ ⟨p,rfl⟩
  let s := fun j : Modes m => if hj : j ∈ Dm m then
    p (.inr ⟨(tab c).a x j,(tab c).mem _ _ hx hj⟩) else 0
  let u := fun j => rotX (exc (m:=m) e j) (s j)
  let v := fun j => rotY (exc (m:=m) e j) (s j)
  let f : ↥c.1 → ↥(allR m) := fun r => ⟨pre (tab c) r,total _ _⟩
  let a := fun r : ↥c.1 => p (.inl r) * ∏ j : ↥(Dm m), eps (exc (m:=m) e j) (Sharp.bit (I:=Fin m) (f r) j)
  let w := fun y : ↥(allR m) => ∑ r : ↥c.1, if f r = y then a r else 0
  suffices run ((tab c).frames c.1 (Dm m) h).chart p = evalEven w u v by
    rw [this];exact evenMem w u v
  funext z
  simp only [run,Jac.Frames.chart,map_sum,map_prod,map_mul,map_add,MvPolynomial.eval_C,
    MvPolynomial.eval_X,evalEven,w,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl;intro r _
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,a]
  rw [mul_assoc,←prod_mul_distrib]
  congr 1
  apply prod_congr rfl;intro j _
  have eq : p (.inr (((tab c).frames c.1 (Dm m) h).label r j)) = s j := by
    unfold s;rw [dif_pos j.2]
    congr 2
    exact Subtype.ext (ha j j.2 r r.2 x hx)
  rw [eq]
  change axis ((tab c).b r j) (s j) (z j) = _
  rw [hb r r.2,swap]
#print axioms long
