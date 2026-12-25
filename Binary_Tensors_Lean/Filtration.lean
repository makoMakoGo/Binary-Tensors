import Patterns
open Finset Aff Binary
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
namespace Family
variable {X I : Type} [Fintype X] [Fintype I]
abbrev Code (X I : Type) := Finset X × (X → I → X) × (X → I → Bool)
def tab (c : Code X I) : Tab X I (I × X) where
  k := Prod.fst
  a x i := (i,c.2.1 x i)
  b := c.2.2
  ka := fun _ _ => rfl
def Valid (D : Finset I) (n : ℕ) (c : Code X I) :=
  c.1.Nonempty ∧ c.1.card ≤ n ∧ (tab c).Two c.1 D
abbrev Index (X : Type) (D : Finset I) (n : ℕ) := {c : Code X I // Valid D n c}
def piece {D : Finset I} {n : ℕ} (c : Index X D n) :=
  (tab c.val).locus c.val.1 D c.property.2.2
def score (D : Finset I) (c : Code X I) := c.1.card + ((tab c).M c.1 D).card
def W (X : Type) (D : Finset I) (n : ℕ) :=
  zcl (⋃ c : Index X D n, piece c)
theorem maxFormula (D : Finset I) (n k : ℕ) (hd : D.Nonempty)
    (le : ∀ c : Index X D n, score D c.val ≤ k)
    (ex : ∃ c : Index X D n, score D c.val = k) : dimEq (W X D n) k := by
  constructor
  · apply upperUnion
    intro c η _ g hg
    exact (((tab c.val).dimension c.val.1 D c.property.2.2 hd).2.1 g hg).trans (le c)
  obtain ⟨c,rfl⟩ := ex
  obtain ⟨η,inst,g,e,hg⟩ := ((tab c.val).dimension c.val.1 D c.property.2.2 hd).2.2
  refine ⟨η,inst,g,e,freeMono ?_ hg⟩
  exact Set.Subset.trans (Set.subset_iUnion piece c) (sub _)
abbrev Words (m : ℕ) := Finset (Fin m)
def Dm (m : ℕ) := Sharp.cols (univ : Finset (Fin m))
theorem dimColumns (m : ℕ) : (Dm m).card=m+1 := by simp [Dm,Sharp.colSize]
def parityCode {m : ℕ} (R : Finset (Words m)) : Code (Words m) (Option (Fin m)) :=
  (R,(fun _ _ => ∅),Sharp.bit)
theorem realize (m n : ℕ) (pos : 1 ≤ n) (hn : n ≤ 2^m) :
    ∃ c : Index (Words m) (Dm m) n, score (Dm m) c.val = n+(m+1) := by
  let U : Finset (Fin m) := univ
  obtain ⟨R,hr,cr⟩ := exists_subset_card_eq (s:=U.powerset) (n:=n) (by simpa [U] using hn)
  have rn : R.Nonempty := card_pos.mp (by omega)
  have dt : (tab (parityCode R)).Two R (Dm m) := by
    intro x hx y hy ne j
    obtain ⟨i,hi,nji,_,b⟩ := Sharp.double U false R hr (by simp) x hx y hy ne j
    exact ⟨i,hi,nji,rfl,b⟩
  refine ⟨⟨parityCode R,rn,cr.le,dt⟩,?_⟩
  change R.card + ((tab (parityCode R)).M R (Dm m)).card = _
  have h : (tab (parityCode R)).M R (Dm m) ⊆ (Dm m).image (fun j => (j,(∅ : Words m))) := by
    intro a ha
    obtain ⟨hi,_,_,e⟩ := (tab (parityCode R)).get _ _ ha
    exact mem_image.mpr ⟨_,hi,e⟩
  have ma := (card_le_card h).trans card_image_le
  have mi := (tab (parityCode R)).minPart R (Dm m) rn
  have := dimColumns m
  omega
theorem dimensions (m n : ℕ) (hm : 2 ≤ m) (hn : n=2^m ∨ n+1=2^m) :
    dimEq (W (Words m) (Dm m) n) (n+(m+1)) := by
  have d := dimColumns m
  have low : 2 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ m by omega)
  apply maxFormula _ _ _ (card_pos.mp (by omega)) _ (realize m n (by omega) (by omega))
  intro c
  obtain ⟨hr,hc,h⟩ := c.property
  obtain ⟨ub,eq⟩ := (tab c.val).componentBound c.val.1 (Dm m) h hr (by omega)
  rw [d,Nat.add_sub_cancel] at ub eq
  unfold score
  omega
#print axioms maxFormula
#print axioms dimensions
