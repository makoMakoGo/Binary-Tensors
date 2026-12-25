import Tensors
import Parity
open Binary Finset Aff
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
namespace Family
abbrev Modes (m : ℕ) := Option (Fin m)
def allR (m : ℕ) := (univ : Finset (Fin m)).powerset
theorem size (m : ℕ) : (allR m).card = 2^m := by simp [allR]
theorem total (m : ℕ) (x : Words m) : x ∈ allR m := by simp [allR]
theorem noneMem (m : ℕ) : (none : Modes m) ∈ Dm m := by simp [Dm,Sharp.cols]
theorem ok (m : ℕ) : (tab (parityCode (allR m))).Two (allR m) (Dm m) := by
  intro x hx y hy ne j
  obtain ⟨i,hi,nji,_,b⟩ := Sharp.double univ false (allR m) (Subset.refl _) (by simp) x hx y hy ne j
  exact ⟨i,hi,nji,rfl,b⟩
def top (m : ℕ) := (tab (parityCode (allR m))).locus (allR m) (Dm m) (ok m)
theorem topPrime (m : ℕ) : primeSet (top m) :=
  ((tab (parityCode (allR m))).dimension _ _ (ok m) ⟨_,noneMem m⟩).1
theorem topSub (m : ℕ) : top m ⊆ W (Words m) (Dm m) (2^m) := by
  intro x hx;apply sub;apply Set.mem_iUnion.mpr
  exact ⟨⟨parityCode (allR m),⟨_,total m ∅⟩,(size m).le,ok m⟩,hx⟩
variable {m : ℕ}
def pre (t : Tab (Words m) (Modes m) (Modes m × Words m)) (x : Words m) :=
  univ.filter fun j : Fin m => t.b x (some j)
def flipB (e b : Bool) : Bool := if e then !b else b
def exc (e : Bool) (j : Modes m) : Bool := if j = none then e else false
def sg (a : Bool) : ℤ := if a then -1 else 1
theorem reindex (c : Code (Words m) (Modes m)) (h : (tab c).Two c.1 (Dm m))
    (hr : c.1.Nonempty) (big : 2^m < c.1.card + m) (hm : 2 ≤ m) :
    ∃ e, ∀ x ∈ c.1, ∀ j, (tab c).b x j =
      flipB (exc e j) (Sharp.bit (pre (tab c) x) j) := by
  let t := tab c
  let a := tab (parityCode (allR m))
  have hn : (Dm m).Nonempty := ⟨_,noneMem m⟩
  have si := t.sameParity _ _ h hn (by rw [dimColumns,Nat.add_sub_cancel];exact big)
  have sa := a.sameParity _ _ (ok m) hn (by rw [dimColumns,Nat.add_sub_cancel,size];omega)
  have head : ∀ x j, t.b x (some j) = Sharp.bit (pre t x) (some j) := by
    intro x j; simp [pre,Sharp.bit]
  have rel : ∀ x, t.parity (Dm m) x * sg (t.b x none) =
      a.parity (Dm m) (pre t x) * sg (Sharp.bit (pre t x) none) := by
    intro x
    have q : (∏ j ∈ (Dm m).erase none, t.sgn x j) =
        ∏ j ∈ (Dm m).erase none, a.sgn (pre t x) j := by
      apply prod_congr rfl
      intro j hj
      cases j with
      | none => exact False.elim ((mem_erase.mp hj).1 rfl)
      | some j => unfold Tab.sgn;rw [head];rfl
    unfold Tab.parity
    rw [←mul_prod_erase _ _ (noneMem m),←mul_prod_erase _ (a.sgn _) (noneMem m),q]
    change sg (t.b x none) * _ * _ = sg (Sharp.bit (pre t x) none) * _ * _
    unfold sg; split_ifs <;> ring
  obtain ⟨y,hy⟩ := hr
  refine ⟨decide (t.b y none ≠ Sharp.bit (pre t y) none),?_⟩
  intro x hx j
  cases j with
  | some j => exact head x j
  | none =>
    have nz : a.parity (Dm m) (pre t y) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro i _; unfold Tab.sgn;split <;> decide
    have ry := rel y
    have rx := rel x
    rw [si x hx y hy,sa _ (total _ _) _ (total _ (pre t y))] at rx
    change t.b x none = flipB (decide (t.b y none ≠ Sharp.bit (pre t y) none))
      (Sharp.bit (pre t x) none)
    generalize t.parity (Dm m) y = u at ry rx
    generalize a.parity (Dm m) (pre t y) = v at ry rx nz
    generalize t.b y none = b at ry ⊢
    generalize t.b x none = d at rx ⊢
    generalize Sharp.bit (pre t y) none = p at ry ⊢
    generalize Sharp.bit (pre t x) none = q at rx ⊢
    cases b <;> cases d <;> cases p <;> cases q <;> simp [sg,flipB] at ry rx ⊢ <;> omega
#print axioms reindex
