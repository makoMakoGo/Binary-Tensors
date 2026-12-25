import Arbitrary
open Binary Finset Aff
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
namespace Family
variable {m : ℕ}

/-- In the full parity code, fix the bit of mode j to zero. Give each
surviving row its own independent label in that mode. -/
def halfRows (j : ↥(Dm m)) := (allR m).filter (fun x => Sharp.bit x j.val = false)
def halfCode (j : ↥(Dm m)) : Code (Words m) (Modes m) :=
  (halfRows j, fun x i => if i = j.val then x else ∅, Sharp.bit)

theorem halfZero (j : ↥(Dm m)) : ∅ ∈ halfRows j := by
  refine mem_filter.mpr ⟨total m _,?_⟩
  cases j.val <;> simp [Sharp.bit]

theorem halfTwo (j : ↥(Dm m)) : (tab (halfCode j)).Two (halfRows j) (Dm m) := by
  intro x hx y hy ne k
  obtain ⟨a,ha,u,_,d⟩ := ok m x (total m x) y (total m y) ne k
  have aj : a ≠ j.val := by
    rintro rfl
    exact d ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  exact ⟨a,ha,u,by simp [tab,halfCode,aj],d⟩

/-- Each color class injects into the cube after deleting the fixed
coordinate and any second coordinate, so both classes attain half size. -/
theorem halfSize (hm : 2 ≤ m) (j : ↥(Dm m)) :
    (halfRows j).card = 2^(m-1) := by
  let R := fun b : Bool => (allR m).filter fun x => Sharp.bit x j.val = b
  have cd := dimColumns m
  have ce := card_erase_add_one j.property
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((Dm m).erase j.val).card by omega)
  have card := card_erase_add_one hk
  have bound : ∀ b, (R b).card ≤ 2^(m-1) := by
    intro b
    have th : Cube.Thin (Sharp.bit (I:=Fin m)) (R b) (((Dm m).erase j.val).erase k) := by
      intro x hx y hy ne
      obtain ⟨i,hi,n,_,d⟩ := ok m x (total _ _) y (total _ _) ne k
      have nj : i ≠ j.val := by
        intro eq; subst i
        exact d ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      exact ⟨i,mem_erase.mpr ⟨n,mem_erase.mpr ⟨nj,hi⟩⟩,d⟩
    have h := Cube.single _ _ _ th
    rwa [show (((Dm m).erase j.val).erase k).card = m-1 by omega] at h
  have dis : Disjoint (R false) (R true) := by
    apply disjoint_left.mpr; intro x hx hy
    exact Bool.false_ne_true ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have eq : R false ∪ R true = allR m := by
    ext x; simp [R,total]
  have add := card_union_of_disjoint dis
  rw [eq,size,show 2^m = 2^(m-1)*2 by
    conv => lhs; arg 2; rw [show m=m-1+1 by omega]
    rw [pow_succ]] at add
  change (R false).card = _
  have := bound true
  exact le_antisymm (bound false) (by omega)

def half (j : ↥(Dm m)) := (tab (halfCode j)).locus (halfRows j) (Dm m) (halfTwo j)

private theorem distinctLabels {X I A : Type} (t : Tab X I A) (R : Finset X)
    (D : Finset I) (j : I) (hj : j ∈ D) (inj : Function.Injective (fun x => t.a x j)) :
    (t.part (t.M R D) j).card = R.card := by
  rw [t.partEq R D hj]
  exact card_image_of_injective R inj

theorem halfDimension (hm : 2 ≤ m) (j : ↥(Dm m)) :
    primeSet (half j) ∧ dimEq (half j) (2^m+m) := by
  let t := tab (halfCode j)
  have hr : (halfRows j).Nonempty := ⟨_,halfZero j⟩
  have label : (t.part (t.M (halfRows j) (Dm m)) j.val).card = (halfRows j).card := by
    apply distinctLabels _ _ _ _ j.property
    intro x y e
    simpa [t,tab,halfCode] using e
  have eq : (halfRows j).card + (t.M (halfRows j) (Dm m)).card = 2^m+m := by
    rw [←t.parts _ _ _ (Subset.refl _),←sum_erase_add _ _ j.property,label]
    rw [sum_const_nat (m:=1) (by
      intro i hi
      obtain ⟨ne,u⟩ := mem_erase.mp hi
      apply t.onePart _ _ u hr
      rintro ⟨x,_,y,_,h⟩
      simp [t,tab,halfCode,ne] at h)]
    rw [card_erase_of_mem j.property,dimColumns,halfSize hm j]
    have e : 2^(m-1)*2=2^m := by rw [←pow_succ,show m-1+1=m by omega]
    omega
  rw [←eq]
  exact t.dimension _ _ (halfTwo j) ⟨_,j.property⟩

theorem halfSub (hm : 2 ≤ m) (j : ↥(Dm m)) {s : ℕ} (hs : 2^(m-1) ≤ s) :
    half j ⊆ unrestricted (Dm m) s := by
  rw [pool hm,identification]
  intro x hx
  apply sub
  exact Set.mem_iUnion.mpr ⟨⟨halfCode j,⟨_,halfZero j⟩,
    (halfSize hm j).le.trans hs,halfTwo j⟩,hx⟩

theorem plateau (hm : 2 ≤ m) {s : ℕ} (lo : 2^(m-1) ≤ s) (hi : s < 2^m) :
    dimEq (unrestricted (Dm m) s) (2^m+m) := by
  have a : upper (unrestricted (Dm m) (2^m-1)) (2^m-1+(m+1)) := (main hm).2.1.1
  have h : unrestricted (Dm m) s ⊆ unrestricted (Dm m) (2^m-1) := by
    rw [pool hm,pool hm,identification,identification]
    exact inc (by omega)
  constructor
  · intro κ inst g hg
    have := a g (freeMono h hg)
    omega
  obtain ⟨κ,inst,g,e,hg⟩ := (halfDimension hm (lastD m)).2.2
  exact ⟨κ,inst,g,e,freeMono (halfSub hm _ lo) hg⟩

#print axioms halfDimension
#print axioms plateau
end Family
