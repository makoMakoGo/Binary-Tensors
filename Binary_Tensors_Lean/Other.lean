import BoundaryFamily
open Binary Aff Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
namespace Aff
variable {ι α : Type} [Fintype α]
theorem inPiece (P : α → Set (E ι)) (closed : ∀ a, zcl (P a) = P a)
    {Y : Set (E ι)} (pr : primeSet Y) (inc : Y ⊆ zcl (⋃ a, P a)) :
    ∃ a, Y ⊆ P a := by
  by_contra h
  push_neg at h
  have e : ∀ a, ∃ p, van (P a) p ∧ ¬van Y p := by
    intro a
    by_contra w
    push_neg at w
    apply h a; rw [←closed a]
    exact fun x hx p hp => w p hp _ hx
  choose f hf nf using e
  have nv : ∀ s : Finset α, ¬van Y (∏ a ∈ s, f a) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro v
      obtain ⟨x,hx⟩ := pr.1
      have := v _ hx; simp at this
    | @insert a s ha ih =>
      rw [prod_insert ha]
      exact fun w => (pr.2 _ _ w).elim (nf a) ih
  apply nv univ
  intro x hx; apply inc hx
  intro y hy
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hy
  rw [map_prod]
  exact prod_eq_zero (mem_univ a) (hf a y ha)

theorem extension (P : α → Set (E ι)) (cl : ∀ a, zcl (P a) = P a)
    (pr : ∀ a, primeSet (P a)) (k : α) :
    ∃ a, P k ⊆ P a ∧ component (zcl (⋃ i, P i)) (P a) := by
  let S := {i | P k ⊆ P i}
  obtain ⟨a,hk,hmax⟩ := Set.Finite.exists_maximal_wrt P S (Set.toFinite S)
    ⟨k,Set.Subset.refl _⟩
  refine ⟨a,hk,cl a,pr a,(Set.subset_iUnion P a).trans (sub _),?_⟩
  intro Y _ p i j
  obtain ⟨b,l⟩ := inPiece P cl p j
  have e : P a = P b := hmax b (Set.Subset.trans hk (i.trans l)) (i.trans l)
  exact Set.Subset.antisymm (e.symm ▸ l) i
end Aff
namespace Family
theorem secondComponent {m : ℕ} (hm : 2 ≤ m) :
    ∃ Y n, component (zcl (tensors (Words m) (Dm m) (2^m))) Y ∧
      Y ≠ top m ∧ dimEq Y n ∧ 2^m+2 ≤ n := by
  rw [identification]
  have d := dimColumns m
  have hn : (Dm m).Nonempty := ⟨none,noneMem m⟩
  have pr : ∀ a : Index (Words m) (Dm m) (2^m), primeSet (piece a) :=
    fun a => ((tab a.val).dimension _ _ a.property.2.2 hn).1
  obtain ⟨a,inc,ca⟩ := extension piece (fun _ => zclosed _) pr (bidx hm)
  have da := ((tab a.val).dimension _ _ a.property.2.2 hn).2
  refine ⟨piece a,_,ca,?_,da,?_⟩
  · intro e
    have mem := inc (inside hm)
    rw [e] at mem
    exact Outside.notClosure _ (many hm) (topParity hm mem)
  let t := tab (boundaryCode m)
  have low : (Rb m).card + (t.M (Rb m) (Dm m)).card ≤ score (Dm m) a.val :=
    compare (t.dimension _ _ (legal hm) hn).2.2 da.1 inc
  have r : (Dm m).card < (t.M (Rb m) (Dm m)).card := by
    let f := t.a ∅
    have sub : insert (t.a (U m) none) ((Dm m).image f) ⊆ t.M (Rb m) (Dm m) := by
      apply insert_subset_iff.mpr
      refine ⟨t.mem _ _ (allMem hm) (noneMem m),?_⟩
      intro y hy;obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact t.mem _ _ (zeroMem m) hj
    have ne : t.a (U m) none ∉ (Dm m).image f := by
      intro e;obtain ⟨j,_,eq⟩ := mem_image.mp e
      have nj : j = none := congrArg Prod.fst eq;subst j
      simp [f,t,tab,boundaryCode,special,nn hm,Ne.symm (nn hm)] at eq
    have z := card_le_card sub
    rw [card_insert_of_not_mem ne,card_image_of_injective _ (fun _ _ h => t.uniq h)] at z
    exact z
  have := totalB m
  unfold score at low
  omega
#print axioms secondComponent
