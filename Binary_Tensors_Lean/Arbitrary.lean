import Other
open Aff Binary Plane Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
namespace Family
variable {X Y I : Type} [Fintype Y] {D : Finset I} {m n : ℕ}
def pairwise (R : Finset X) (D : Finset I) (u : X → I → V) :=
  ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∀ j : I, ∃ i ∈ D, i ≠ j ∧ u x i ⬝ᵥ u y i = 0
theorem lengthBound (hd : 2 ≤ D.card) (R : Finset X) (hr : R.Nonempty)
    (u : X → I → V) (nu : ∀ x i, u x i ≠ 0) (ho : pairwise R D u) :
    R.card ≤ 2^(D.card-1) := by
  choose s b a hs ha he using fun x i => splitV (u x i) (nu x i)
  let t : Tab X I I := ⟨id,fun _ j => j,b,fun _ _ => rfl⟩
  have hh : t.Two R D := by
    intro x hx y hy ne j
    obtain ⟨i,hi,hji,e⟩ := ho x hx y hy ne j
    rw [he,he y] at e
    exact ⟨i,hi,hji,rfl,(same (hs x i) (hs y i) (ha x i) (ha y i) e).2⟩
  have := (t.componentBound R D hh hr hd).1
  have := t.minPart R D hr
  omega

theorem transfer (hd : 2 ≤ D.card) (hY : 2^(D.card-1) ≤ Fintype.card Y) :
    tensors X D n ⊆ tensors Y D n := by
  rintro T ⟨R,u,w,hr,hc,nu,ho,hT⟩
  have r := (lengthBound hd R hr u nu ho).trans hY
  obtain ⟨S,_,cs⟩ := exists_subset_card_eq (s:=(univ : Finset Y)) (n:=R.card) (by simpa using r)
  let e : ↥S ≃ ↥R := Fintype.equivOfCardEq (by simpa using cs)
  obtain ⟨x,hx⟩ := hr
  let f := fun y => if hy : y ∈ S then (e ⟨y,hy⟩).val else x
  have fe : ∀ y : ↥S, f y = e y := fun y => dif_pos y.2
  have mm : ∀ y ∈ S, f y ∈ R := by
    intro y hy;unfold f;rw [dif_pos hy]; exact (e ⟨y,hy⟩).2
  refine ⟨S,u ∘ f,w ∘ f,card_pos.mp (by rw [cs];exact card_pos.mpr ⟨x,hx⟩),
    cs.le.trans hc,fun y => nu (f y),?_,?_⟩
  · intro a ha b hb ne j
    have e1 : f a ≠ f b := by
      intro eq
      unfold f at eq
      rw [dif_pos ha,dif_pos hb] at eq
      exact ne (congrArg Subtype.val (e.injective (Subtype.ext eq)))
    exact ho _ (mm a ha) _ (mm b hb) e1 j
  intro z
  rw [hT]
  symm
  apply Fintype.sum_equiv e
  intro y; simp only [Function.comp_apply,fe]
def unrestricted (D : Finset I) (n : ℕ) : Set (Jac.V D) :=
  zcl (⋃ k : ℕ, tensors (Fin k) D n)
theorem pool (hm : 2 ≤ m) (n : ℕ) :
    unrestricted (Dm m) n = zcl (tensors (Words m) (Dm m) n) := by
  have h : 2 ≤ (Dm m).card := by rw [dimColumns];omega
  have sizeW : 2^((Dm m).card-1) ≤ Fintype.card (Words m) := by
    rw [dimColumns,Nat.add_sub_cancel]
    simp [Words]
  apply Set.Subset.antisymm
  · apply mono; exact Set.iUnion_subset (fun _ => transfer h sizeW)
  apply mono
  exact Set.Subset.trans (transfer (Y:=Fin (2^m)) h (by simp [dimColumns]))
    (Set.subset_iUnion (fun k => tensors (Fin k) (Dm m) n) (2^m))
theorem main (hm : 2 ≤ m) :
    let N := 2^m
    let V := unrestricted (Dm m) N
    dimEq V (N+(m+1)) ∧ dimEq (unrestricted (Dm m) (N-1)) (N-1+(m+1)) ∧
      V = top m ∪ unrestricted (Dm m) (N-m) ∧
      component V (top m) ∧ (∀ Y, component V Y → lower Y (N+(m+1)) → Y = top m) ∧
      ∃ Y n, component V Y ∧ Y ≠ top m ∧ dimEq Y n ∧ N+2 ≤ n := by
  dsimp only
  rw [pool hm,pool hm,pool hm]
  have pos : 0 < 2^m := by positivity
  refine ⟨binaryDimension m _ hm (Or.inl rfl),binaryDimension m _ hm (Or.inr (by omega)),?_,
    (uniqueComponent hm).1,(uniqueComponent hm).2,secondComponent hm⟩
  rw [identification,identification]
  exact unionTop hm (by omega) (by omega)
#print axioms lengthBound
#print axioms transfer
#print axioms main
def allLengths (D : Finset I) : Set (Jac.V D) :=
  zcl (⋃ n : ℕ, ⋃ k : ℕ, tensors (Fin k) D n)
theorem stabilization (hd : 2 ≤ D.card) :
    allLengths D = unrestricted D (2^(D.card-1)) := by
  apply Set.Subset.antisymm
  · apply mono
    intro T h
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hn
    obtain ⟨R,u,w,hr,_,nu,ho,hT⟩ := hk
    exact Set.mem_iUnion.mpr ⟨k,R,u,w,hr,lengthBound hd R hr u nu ho,nu,ho,hT⟩
  apply mono
  exact Set.subset_iUnion (fun n => ⋃ k, tensors (Fin k) D n) _
theorem allDimension (hm : 2 ≤ m) :
    dimEq (allLengths (Dm m)) (2^m+(m+1)) := by
  rw [stabilization (by rw [dimColumns];omega),dimColumns,Nat.add_sub_cancel]
  exact (main hm).1
#print axioms allDimension
