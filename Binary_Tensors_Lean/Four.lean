import Threshold
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedVariables false
namespace Binary.Tab
variable {X I A : Type} (t : Tab X I A) (R : Finset X) (D : Finset I)

theorem partEq {j : I} (hj : j ∈ D) :
    t.part (t.M R D) j = R.image (fun x => t.a x j) := by
  ext a
  constructor
  · intro m
    obtain ⟨ha,e⟩ := mem_filter.mp m
    obtain ⟨_,x,hx,h⟩ := t.get _ _ ha
    rw [e] at h; exact mem_image.mpr ⟨x,hx,h⟩
  · intro m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨t.mem R D hx hj,t.ka _ _⟩
theorem onePart {j : I} (hj : j ∈ D) (hr : R.Nonempty) (n : ¬t.mixed R j) :
    (t.part (t.M R D) j).card = 1 := by
  rw [t.partEq R D hj]
  obtain ⟨x,hx⟩ := hr
  apply card_eq_one.mpr
  refine ⟨t.a x j,?_⟩
  ext a
  simp only [mem_singleton,mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩; exact Classical.byContradiction (fun e => n ⟨y,hy,x,hx,e⟩)
  exact fun e => ⟨x,hx,e.symm⟩

def hit (x y : X) (j : I) : ℕ := if t.clash x y j then 1 else 0
theorem hits (h : t.Two R D) (hd : D.Nonempty) {x y : X} (hx : x ∈ R)
    (hy : y ∈ R) (n : x ≠ y) : 2 ≤ ∑ j ∈ D, t.hit x y j := by
  obtain ⟨k,hk,_,c⟩ := h x hx y hy n hd.choose
  obtain ⟨l,hl,ne,b⟩ := h x hx y hy n k
  unfold hit
  rw [←card_filter]
  exact one_lt_card.mpr ⟨l,mem_filter.mpr ⟨hl,b⟩,k,mem_filter.mpr ⟨hk,c⟩,ne⟩

theorem three (x y z : X) (j : I) :
    (#{t.a x j,t.a y j,t.a z j}) + t.hit x y j + t.hit x z j + t.hit y z j ≤ 3 := by
  have bd : t.hit x y j + t.hit x z j + t.hit y z j ≤ 2 := by
    by_cases a : t.clash x y j
    · by_cases b : t.clash x z j
      · have c : ¬t.clash y z j := fun e => e.2 ((Bool.eq_not_of_ne a.2.symm).trans
          (Bool.eq_not_of_ne b.2.symm).symm)
        simp [hit,a,b,c]
      unfold hit; split_ifs <;> omega
    unfold hit; split_ifs <;> omega
  by_cases a : t.a x j = t.a y j
  · by_cases b : t.a x j = t.a z j
    · rw [←a,←b]; simp only [insert_eq_of_mem,mem_singleton,card_singleton]; omega
    have c : ¬t.clash x z j := fun e => b e.1
    have d : ¬t.clash y z j := fun e => b (a.trans e.1)
    rw [a,insert_idem]
    have lt := card_le_two (a:=t.a y j) (b:=t.a z j)
    unfold hit; split_ifs <;> omega
  have c : ¬t.clash x y j := fun e => a e.1
  by_cases b : t.a x j = t.a z j
  · have d : ¬t.clash y z j := fun e => a (b.trans e.1.symm)
    rw [b,insert_eq_of_mem (by simp : t.a z j ∈ ({t.a y j,t.a z j} : Finset A))]
    have lt := card_le_two (a:=t.a y j) (b:=t.a z j)
    unfold hit; split_ifs <;> omega
  have e : ¬t.clash x z j := fun g => b g.1
  by_cases f : t.a y j = t.a z j
  · rw [f,insert_eq_of_mem (show t.a z j ∈ ({t.a z j}:Finset A) by simp)]
    have lt := card_le_two (a:=t.a x j) (b:=t.a z j)
    unfold hit; split_ifs <;> omega
  have g : ¬t.clash y z j := fun u => f u.1
  simpa [hit,c,e,g] using (show #{t.a x j,t.a y j,t.a z j} +
    t.hit x y j + t.hit x z j + t.hit y z j ≤ 3 from by
      simpa [hit,c,e,g] using card_le_three (a:=t.a x j) (b:=t.a y j) (c:=t.a z j))

def maximum4 (r : ℕ) := if r = 1 then 4 else if r ≤ 3 then 6 else if r=4 then 7
  else if r=5 then 5 else 4
theorem fourUpper (h : t.Two R D) (hd : D.card=4) (hr : R.Nonempty) :
    (t.M R D).card ≤ maximum4 R.card := by
  have nd := card_pos.mp (show 0 < D.card by omega)
  have pr := card_pos.mpr hr
  have co := t.parts R D _ (Subset.refl _)
  have b := t.componentBound R D h hr (by omega)
  rw [hd] at b; simp at b
  have const : (∑ _ ∈ D, (1:ℕ)) = 4 := by simp [hd]
  by_cases a : R.card=1
  · obtain ⟨x,hx⟩ := card_eq_one.mp a
    rw [←co,sum_const_nat (m:=1) (by intro j hj;rw [t.partEq R D hj,hx];simp)];simp [hd,maximum4,a]
  by_cases c : R.card=2
  · obtain ⟨x,y,n,e⟩ := card_eq_two.mp c
    have hc := t.hits R D h nd (x:=x) (y:=y) (by simp [e]) (by simp [e]) n
    have l : ∀ j ∈ D, (t.part (t.M R D) j).card + t.hit x y j ≤ 2 := by
      intro j hj
      rw [t.partEq R D hj,e]; simp only [image_insert,image_singleton]
      by_cases u : t.clash x y j
      · simp [hit,u,u.1]
      simpa [hit,u] using card_le_two (a:=t.a x j) (b:=t.a y j)
    have s := sum_le_sum l
    rw [sum_add_distrib,co,sum_const,hd] at s
    simp [maximum4,c]; simp at s;omega
  by_cases c3 : R.card=3
  · obtain ⟨x,y,z,n,m,r,e⟩ := card_eq_three.mp c3
    have hx : x ∈ R := by simp [e]
    have hy : y ∈ R := by simp [e]
    have hz : z ∈ R := by simp [e]
    have := t.hits R D h nd hx hy n
    have := t.hits R D h nd hx hz m
    have := t.hits R D h nd hy hz r
    have l : ∀ j ∈ D, (t.part (t.M R D) j).card +
        t.hit x y j + t.hit x z j + t.hit y z j ≤ 3 := by
      intro j hj
      rw [t.partEq R D hj,e]; simp only [image_insert,image_singleton]
      exact t.three x y z j
    have s := sum_le_sum l
    simp only [sum_add_distrib,co,sum_const,hd,nsmul_eq_mul,Nat.cast_id] at s
    simp [maximum4,c3]; omega
  by_cases c4 : R.card=4
  · simp [maximum4,c4]; omega
  by_cases m : ∃ j ∈ D, t.mixed R j
  · obtain ⟨j,hj,mj⟩ := m
    have ub := (t.cubeBound R D h hj mj).1
    rw [card_erase_of_mem hj,hd] at ub
    simp at ub
    have c5 : R.card=5 := by omega
    obtain ⟨f,_,oth⟩ := t.boundary R D h hd.ge (by rw [hd,c5];decide) hj mj
    rw [←co,←sum_erase_add _ _ hj,t.partEq R D hj,f]
    rw [sum_const_nat (m:=1) (by
      intro k hk
      obtain ⟨ne,mm⟩ := mem_erase.mp hk
      exact t.onePart R D mm hr (oth k mm ne))]
    simp [card_erase_of_mem hj,hd,c5,maximum4]
  push_neg at m
  rw [←co]
  have e := sum_congr (s₁:=D) (s₂:=D) rfl (fun j hj => t.onePart R D hj hr (m j hj))
  rw [e,const]; unfold maximum4; split_ifs <;> omega


#print axioms fourUpper
end Binary.Tab
namespace Examples
open Binary
def E := Finset.range 4
-- Each number is 2 * the component index plus the bit on its side.
def rows (r : ℕ) : List (List ℕ) :=
  if r=2 then [[0,0,0,0],[1,1,2,2]]
  else if r ≤ 4 then [[0,0,0,0],[0,1,1,2],[1,0,1,4],[1,1,0,6]]
  else if r=5 then [[0,0,0,2],[1,1,0,0],[1,0,1,0],[0,1,1,0],[1,1,1,1]]
  else [[0,0,0,0],[1,1,0,0],[1,0,1,0],[1,0,0,1],
        [0,1,1,0],[0,1,0,1],[0,0,1,1],[1,1,1,1]]
def entry (r x j : ℕ) : ℕ := ((rows r)[x]?.getD [])[j]?.getD 0
def tb (r : ℕ) : Tab ℕ ℕ (ℕ × ℕ) where
  k := Prod.fst
  a x j := (j,entry r x j / 2)
  b x j := decide (entry r x j % 2 = 1)
  ka := fun _ _ => rfl
def pairs (r x y : ℕ) := E.filter fun j =>
  (entry r x j / 2 = entry r y j / 2 ∧ entry r x j % 2 ≠ entry r y j % 2)
def check (r : ℕ) : Bool :=
  decide (∀ x ∈ range r, ∀ y ∈ range r, x ≠ y → 2 ≤ (pairs r x y).card) &&
  decide ((∑ j ∈ E, ((range r).image fun x => (j,entry r x j / 2)).card) = Tab.maximum4 r)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem finite : ∀ r ∈ range 9, r ≠ 0 → check r = true := by decide +kernel

theorem witness {r : ℕ} (lo : 1 ≤ r) (hi : r ≤ 8) :
    (tb r).Two (range r) E ∧ ((tb r).M (range r) E).card = Tab.maximum4 r := by
  have h := finite r (mem_range.mpr (by omega)) (by omega)
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  constructor
  · intro x hx y hy ne i
    obtain ⟨k,hk,l,hl,dif⟩ := one_lt_card.mp (h.1 x hx y hy ne)
    have get : ∀ j ∈ pairs r x y, j ∈ E ∧ (tb r).clash x y j := by
      intro j hj
      obtain ⟨m,e,n⟩ := mem_filter.mp hj
      refine ⟨m,?_,?_⟩
      · simp [tb,e]
      · simp [tb];omega
    by_cases m : k=i
    · exact ⟨l,(get l hl).1,by omega,(get l hl).2⟩
    exact ⟨k,(get k hk).1,m,(get k hk).2⟩
  · rw [←(tb r).parts (range r) E _ (Subset.refl _),←h.2]
    apply sum_congr rfl
    intro j hj
    rw [(tb r).partEq _ _ hj]
    simp [tb];congr 2; apply Subsingleton.elim
#print axioms witness

