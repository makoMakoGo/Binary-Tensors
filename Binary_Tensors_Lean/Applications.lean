import Components
open Binary Finset Aff
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
namespace Binary.Tab
variable {X I A : Type} (t : Tab X I A) (R : Finset X) (D : Finset I)
theorem critical (h : t.Two R D) (hd : 4 ≤ D.card)
    (eq : R.card+(D.card-1)=2^(D.card-1)) {j : I} (hj : j ∈ D) (hm : t.mixed R j) :
    primeSet (t.locus R D h) ∧ dimEq (t.locus R D h) (2^(D.card-1)+2) := by
  obtain ⟨f,_,oth⟩ := t.boundary R D h hd eq hj hm
  have hr : R.Nonempty := by obtain ⟨x,hx,_⟩ := hm;exact ⟨x,hx⟩
  have e : R.card + (t.M R D).card = 2^(D.card-1)+2 := by
    rw [←t.parts R D _ (Subset.refl _),←sum_erase_add _ _ hj,t.partEq R D hj,f]
    rw [sum_const_nat (m:=1) (by
      intro k hk
      obtain ⟨ne,mm⟩ := mem_erase.mp hk
      exact t.onePart R D mm hr (oth k mm ne))]
    rw [card_erase_of_mem hj,mul_one];omega
  rw [← e]
  exact t.dimension R D h ⟨_,hj⟩
#print axioms critical
end Binary.Tab
namespace OrderFour
open Family
def dim4 (n : ℕ) := if n=1 then 5 else if n=2 then 8 else if n=3 then 9
  else if n≤7 then 11 else 12
def pick (n : ℕ) := if n ≤ 4 then n else if n=8 then 8 else 4
abbrev D := (univ : Finset (Fin 4))
def rows (k : ℕ) := (univ : Finset (Fin 8)).filter fun r => r.val < k
def tag (k : ℕ) (r : Fin 8) (i : Fin 4) : Fin 8 :=
  ⟨Examples.entry k r i / 2 % 8, Nat.mod_lt _ (by decide)⟩
def side (k : ℕ) (r : Fin 8) (i : Fin 4) := decide (Examples.entry k r i % 2 = 1)
def code (k : ℕ) : Code (Fin 8) (Fin 4) := (rows k,tag k,side k)
def good (n : ℕ) := let k := pick n
  decide (0 < (rows k).card ∧ (rows k).card ≤ n ∧
    (∀ x ∈ rows k, ∀ y ∈ rows k, x ≠ y → ∀ j : Fin 4, ∃ i ∈ D, i ≠ j ∧
      tag k x i = tag k y i ∧ side k x i ≠ side k y i) ∧
    (rows k).card + (∑ i ∈ D, ((rows k).image (fun x => (i,tag k x i))).card) = dim4 n)
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 20000 in
theorem test : ∀ n ∈ range 9, n ≠ 0 → good n = true := by decide +kernel
theorem table (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 8) :
    dimEq (zcl (tensors (Fin 8) D n)) (dim4 n) := by
  rw [identification]
  apply maxFormula _ _ _ ⟨0,mem_univ _⟩
  · intro c
    obtain ⟨r,p,h⟩ := c.property
    have a := (tab c.val).fourUpper _ _ h (by decide) r
    have b := card_pos.mpr r
    unfold score dim4;unfold Tab.maximum4 at a
    split_ifs at * <;> omega
  have q := test n (mem_range.mpr (by omega)) (by omega)
  simp only [good,decide_eq_true_eq] at q
  obtain ⟨r,u,p,e⟩ := q
  have h : (tab (code (pick n))).Two (rows (pick n)) D := by
    intro x hx y hy ne j
    obtain ⟨i,hi,nji,t,b⟩ := p x hx y hy ne j
    exact ⟨i,hi,nji,congrArg (Prod.mk i) t,b⟩
  refine ⟨⟨code (pick n),card_pos.mp r,u,h⟩,?_⟩
  let t := tab (code (pick n))
  change (rows (pick n)).card + (t.M (rows (pick n)) D).card = _
  rw [← t.parts _ _ _ (Subset.refl _),←e]
  congr 1
  apply sum_congr rfl;intro i hi
  rw [t.partEq _ _ hi]
  simp [t,tab,code];congr 2; apply Subsingleton.elim
#print axioms table
