import Threshold
import Mathlib.Data.Int.Basic
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedVariables false
namespace Binary.Tab
variable {X I A : Type} (t : Tab X I A) (R : Finset X) (D : Finset I)

def sgn (x : X) (i : I) : ℤ := if t.b x i then -1 else 1
def parity (x : X) := ∏ i ∈ D, t.sgn x i
theorem opposite {x y : X} {i : I} (e : t.b x i ≠ t.b y i) :
    t.sgn x i = - t.sgn y i := by
  simp only [sgn,Bool.eq_not_of_ne e];cases t.b y i <;> simp
theorem sameParity (h : t.Two R D) (hd : D.Nonempty)
    (r : 2^(D.card-1) < R.card+(D.card-1)) :
    ∀ x ∈ R, ∀ y ∈ R, t.parity D x = t.parity D y := by
  obtain ⟨j,hj⟩ := hd
  have th : Cube.Thin t.b R (D.erase j) := by
    intro x hx y hy ne
    obtain ⟨l,hl,n,c⟩ := h x hx y hy ne j
    exact ⟨l,mem_erase.mpr ⟨n,hl⟩,c.2⟩
  have sa : Cube.Safe t.b (t.parity D) R (D.erase j) := by
    intro x hx y hy dif i
    have ne : x ≠ y := by rintro rfl;exact dif rfl
    apply Classical.byContradiction;intro fail
    push_neg at fail
    obtain ⟨k,hk,n,c⟩ := h x hx y hy ne j
    have km := mem_erase.mpr ⟨n,hk⟩
    have ki : k=i := Classical.byContradiction (fun d => c.2 (fail k km d))
    subst i
    obtain ⟨l,hl,m,d⟩ := h x hx y hy ne k
    have lj : l=j := Classical.byContradiction (fun q => d.2 (fail l (mem_erase.mpr ⟨q,hl⟩) m))
    subst l
    have p : ∏ i ∈ (D.erase j).erase k, t.sgn x i = ∏ i ∈ (D.erase j).erase k, t.sgn y i := by
      apply prod_congr rfl;intro i mi
      have e := fail i (mem_erase.mp mi).2 (mem_erase.mp mi).1
      unfold sgn;rw [e]
    apply dif
    unfold parity
    rw [←mul_prod_erase _ _ hj,←mul_prod_erase D (t.sgn y) hj,
      ←mul_prod_erase _ _ km,←mul_prod_erase _ (t.sgn y) km,
      t.opposite c.2,t.opposite d.2,p];ring
  intro x hx y hy
  apply Classical.byContradiction;intro ne
  have ub := (Cube.cubeCut _ _ _ _ th sa ⟨x,hx,y,hy,ne⟩).1
  rw [card_erase_of_mem hj] at ub;omega
#print axioms sameParity

