import Alignment
open Binary Finset Aff
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Aff
variable {ι : Type} {S T Y : Set (E ι)} {n m : ℕ}
theorem zclosed (S : Set (E ι)) : zcl (zcl S) = zcl S :=
  Set.Subset.antisymm (absorb (Set.Subset.refl _)) (sub _)
theorem zunion (s : zcl S = S) (t : zcl T = T) : zcl (S ∪ T) = S ∪ T := by
  apply Set.Subset.antisymm _ (sub _)
  intro x hx
  by_contra h
  rw [←s,←t] at h
  simp only [Set.mem_union,zcl,Set.mem_setOf_eq] at h
  push_neg at h
  obtain ⟨⟨p,hp,a⟩,q,hq,b⟩ := h
  apply mul_ne_zero a b
  rw [← map_mul]
  apply hx
  rintro y (hy|hy)
  · rw [map_mul,hp _ hy,zero_mul]
  rw [map_mul,hq _ hy,mul_zero]
theorem either (s : zcl S = S) (t : zcl T = T) (pr : primeSet Y)
    (inc : Y ⊆ S ∪ T) : Y ⊆ S ∨ Y ⊆ T := by
  by_contra h
  rw [← s,← t] at h
  simp only [Set.subset_def,zcl,Set.mem_setOf_eq] at h
  push_neg at h
  obtain ⟨⟨x,hx,p,hp,a⟩,y,hy,q,hq,b⟩ := h
  have v : van Y (p*q) := by
    intro z hz;rcases inc hz with l|r
    · rw [map_mul,hp _ l,zero_mul]
    rw [map_mul,hq _ r,mul_zero]
  exact (pr.2 _ _ v).elim (fun w => a (w _ hx)) (fun w => b (w _ hy))
theorem compare (l : lower S n) (u : upper T m) (h : S ⊆ T) : n ≤ m := by
  obtain ⟨κ,i,g,rfl,hg⟩ := l
  exact u g (freeMono h hg)
def component (W S : Set (E ι)) := zcl S = S ∧ primeSet S ∧ S ⊆ W ∧
  ∀ Y, zcl Y = Y → primeSet Y → S ⊆ Y → Y ⊆ W → Y = S
theorem uniqueMax (s : zcl S = S) (t : zcl T = T) (pr : primeSet S)
    (ds : dimEq S n) (dt : upper T m) (lt : m < n) :
    component (S ∪ T) S ∧ ∀ Y, component (S ∪ T) Y → lower Y n → Y = S := by
  have inc : S ⊆ S ∪ T := Set.subset_union_left
  constructor
  · refine ⟨s,pr,inc,?_⟩
    intro Y _ hy is iy
    rcases either s t hy iy with l|r
    · exact Set.Subset.antisymm l is
    exact False.elim ((Nat.not_le.mpr lt) (compare ds.2 dt (is.trans r)))
  intro Y hy ly
  rcases either s t hy.2.1 hy.2.2.1 with l|r
  · exact (hy.2.2.2 S s pr l inc).symm
  exact False.elim ((Nat.not_le.mpr lt) (compare ly dt r))
end Aff
namespace Family
variable {m : ℕ}
theorem topDimension (hm : 2 ≤ m) : dimEq (top m) (2^m+(m+1)) := by
  have h := ((tab (parityCode (allR m))).dimension _ _ (ok m) ⟨_,noneMem m⟩).2
  have e := ((tab (parityCode (allR m))).componentBound _ _ (ok m)
    ⟨_,total m ∅⟩ (by rw [dimColumns];omega)).2.mpr (by rw [dimColumns,Nat.add_sub_cancel,size])
  rw [e,dimColumns,Nat.add_sub_cancel] at h
  exact h
theorem inc {a b : ℕ} (e : a ≤ b) :
    W (Words m) (Dm m) a ⊆ W (Words m) (Dm m) b := by
  apply mono;intro x hx
  obtain ⟨⟨c,hr,hc,h⟩,hp⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨⟨c,hr,hc.trans e,h⟩,hp⟩
theorem unionTop (hm : 2 ≤ m) {a : ℕ} (ha : 2^m ≤ a + m) (hN : a ≤ 2^m) :
    W (Words m) (Dm m) (2^m) = top m ∪ W (Words m) (Dm m) a := by
  apply Set.Subset.antisymm _ (Set.union_subset (topSub m) (inc hN))
  have h : zcl (top m ∪ W (Words m) (Dm m) a) = top m ∪ W (Words m) (Dm m) a :=
    zunion (zclosed _) (zclosed _)
  rw [←h]
  apply mono
  intro x hx
  obtain ⟨⟨c,hr,_,hh⟩,hp⟩ := Set.mem_iUnion.mp hx
  by_cases e : c.1.card ≤ a
  · exact Or.inr (sub _ (Set.mem_iUnion.mpr ⟨⟨c,hr,e,hh⟩,hp⟩))
  exact Or.inl (long c hh hr (by omega) hm hp)
theorem uniqueComponent (hm : 2 ≤ m) :
    let V := zcl (tensors (Words m) (Dm m) (2^m))
    component V (top m) ∧ ∀ Y, component V Y → lower Y (2^m+(m+1)) → Y = top m := by
  have pos : 0 < 2^m := by positivity
  dsimp only
  rw [identification,unionTop hm (a:=2^m-1) (by omega) (by omega)]
  exact uniqueMax (zclosed _) (zclosed _) (topPrime m) (topDimension hm)
    (dimensions m (2^m-1) hm (Or.inr (by omega))).1 (by omega)
#print axioms topDimension
#print axioms unionTop
#print axioms uniqueComponent
