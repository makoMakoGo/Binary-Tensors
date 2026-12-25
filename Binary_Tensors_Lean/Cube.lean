import Equality
import Mathlib.Data.Finset.Powerset
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedVariables false
namespace Binary.Tab
variable {X I A : Type} (t : Tab X I A) (R : Finset X) (D : Finset I)

end Binary.Tab
namespace Cube
variable {X I A : Type} (b : X → I → Bool) (p : X → A) (R : Finset X) (D : Finset I)
def Thin := ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∃ j ∈ D, b x j ≠ b y j
def Safe := ∀ x ∈ R, ∀ y ∈ R, p x ≠ p y → ∀ i : I, ∃ j ∈ D, j ≠ i ∧ b x j ≠ b y j
def Mix := ∃ x ∈ R, ∃ y ∈ R, p x ≠ p y
def Split := ∃ a, (R.filter fun x => p x ≠ a).card = 1
def Goal := R.card + D.card ≤ 2^D.card ∧
    (3 ≤ D.card → R.card + D.card = 2^D.card → Split p R)

theorem single (h : Thin b R D) : R.card ≤ 2^D.card := by
  let w := fun x => D.filter (fun j => b x j = true)
  rw [←card_powerset]
  apply card_le_card_of_injOn w
  · exact fun _ _ => mem_powerset.mpr (filter_subset _ _)
  intro x hx y hy e
  apply Classical.byContradiction; intro n
  obtain ⟨j,hj,z⟩ := h x hx y hy n
  have eq : j ∈ w x ↔ j ∈ w y := by rw [e]
  simp only [w,mem_filter,hj,true_and] at eq
  cases u : b x j <;> cases v : b y j <;> simp_all only [u,v,ne_eq,not_true_eq_false,Bool.false_eq_true,iff_false,not_false_eq_true,iff_true]

theorem pow2 (n : ℕ) : n+1 ≤ 2^n := Nat.lt_two_pow_self
theorem strictPow {n : ℕ} (h : 2 ≤ n) : n+1 < 2^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [pow_succ]; have := pow2 m; omega

theorem pureCase (s : Safe b p R D) (mix : Mix p R) {j : I} (hj : j ∈ D)
    (L T : Finset X) (un : L ∪ T = R) (size : L.card+T.card=R.card)
    (hl : Thin b L (D.erase j)) (ht : Thin b T (D.erase j))
    (pl : ¬Mix p L) (mt : Mix p T → T.card+(D.erase j).card ≤ 2^(D.erase j).card) :
    Goal p R D := by
  let m := (D.erase j).card
  have d : m+1 = D.card := card_erase_add_one hj
  have e : 2^D.card = 2^m*2 := by rw [←d,pow_succ]
  by_cases nl : L.Nonempty
  · obtain ⟨w,hw⟩ := nl
    let O := R.filter (fun x => p x ≠ p w)
    have all : ∀ x ∈ L, p x = p w := by
      intro x hx
      exact Classical.byContradiction fun n => pl ⟨x,hx,w,hw,n⟩
    have sub : O ⊆ T := by
      intro x hx
      obtain ⟨r,n⟩ := mem_filter.mp hx
      rw [←un] at r
      exact (mem_union.mp r).resolve_left fun l => n (all _ l)
    have op : 0 < O.card := by
      obtain ⟨x,hx,y,hy,n⟩ := mix
      by_cases q : p x = p w
      · exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,fun r => n (q.trans r.symm)⟩⟩
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,q⟩⟩
    have dl : Disjoint L O := by
      apply disjoint_left.mpr
      intro x hx ho
      exact (mem_filter.mp ho).2 (all x hx)
    have cross : ∀ x ∈ L, ∀ y ∈ O, ∃ k ∈ D.erase j, b x k ≠ b y k := by
      intro x hx y hy
      obtain ⟨k,hk,ne,diff⟩ := s x (un ▸ mem_union_left T hx) y (mem_filter.mp hy).1
        (fun h => (mem_filter.mp hy).2 (h.symm.trans (all _ hx))) j
      exact ⟨k,mem_erase.mpr ⟨ne,hk⟩,diff⟩
    have th : Thin b (L ∪ O) (D.erase j) := by
      intro x hx y hy n
      rcases mem_union.mp hx with l|l <;> rcases mem_union.mp hy with r|r
      · exact hl x l y r n
      · exact cross x l y r
      · obtain ⟨k,hk,v⟩ := cross y r x l
        exact ⟨k,hk,v.symm⟩
      · exact ht x (sub l) y (sub r) n
    have a := single _ _ _ th
    rw [card_union_of_disjoint dl] at a
    change L.card+O.card ≤ 2^m at a
    by_cases t : Mix p T
    · have f : T.card+m ≤ 2^m := mt t
      exact ⟨by omega,fun _ _ => ⟨p w,show O.card=1 by omega⟩⟩
    · have sub' : T ⊆ O := by
        obtain ⟨x,hx⟩ := card_pos.mp op
        intro y hy
        have eq : p x=p y := Classical.byContradiction fun ne => t ⟨x,sub hx,y,hy,ne⟩
        exact mem_filter.mpr ⟨un ▸ mem_union_right L hy,fun g => (mem_filter.mp hx).2 (eq.trans g)⟩
      have := card_le_card sub'
      have := pow2 m
      exact ⟨by omega,by intro g e'; have := strictPow (n:=m) (by omega); omega⟩
  · have z := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp nl)
    have a : T.card ≤ 2^m := single _ _ _ ht
    have := pow2 m
    exact ⟨by omega,by intro g e'; have := strictPow (n:=m) (by omega); omega⟩

theorem cubeCut (h : Thin b R D) (s : Safe b p R D) (mix : Mix p R) : Goal p R D := by
  generalize hd : D.card=n
  induction n using Nat.strong_induction_on generalizing D R with
  | h n ih =>
    obtain ⟨x,hx,y,hy,diff⟩ := mix
    have ne : x ≠ y := by rintro rfl; exact diff rfl
    obtain ⟨j,hj,_⟩ := h x hx y hy ne
    have mix' : Mix p R := ⟨x,hx,y,hy,diff⟩
    let S := fun v : Bool => R.filter fun x => b x j = v
    have u : S true ∪ S false = R := by ext a; simp [S]; cases b a j <;> simp
    have dis : Disjoint (S true) (S false) := by
      apply disjoint_left.mpr; intro x l r
      have e : true = false := (mem_filter.mp l).2.symm.trans (mem_filter.mp r).2
      cases e
    have sz := card_union_of_disjoint dis
    rw [u] at sz
    have thin : ∀ v, Thin b (S v) (D.erase j) := by
      intro v a ha c hc ne
      obtain ⟨k,hk,df⟩ := h a (mem_filter.mp ha).1 c (mem_filter.mp hc).1 ne
      exact ⟨k,mem_erase.mpr ⟨by rintro rfl;exact df ((mem_filter.mp ha).2.trans
        (mem_filter.mp hc).2.symm),hk⟩,df⟩
    have de := card_erase_add_one hj
    have step : ∀ v, Mix p (S v) → (S v).card+(D.erase j).card ≤ 2^(D.erase j).card := by
      intro v m
      have safe : Safe b p (S v) (D.erase j) := by
        intro a ha c hc ne l
        obtain ⟨k,hk,nk,df⟩ := s a (mem_filter.mp ha).1 c (mem_filter.mp hc).1 ne l
        have e : k ≠ j := by rintro rfl; exact df ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm)
        exact ⟨k,mem_erase.mpr ⟨e,hk⟩,nk,df⟩
      exact (ih _ (show (D.erase j).card < n by omega) _ _ (thin v) safe m rfl).1
    by_cases a : Mix p (S true)
    · by_cases c : Mix p (S false)
      · have := step _ a
        have := step _ c
        obtain ⟨k,hk,nk,_⟩ := s x hx y hy diff j
        have := card_pos.mpr (show (D.erase j).Nonempty from ⟨k,mem_erase.mpr ⟨nk,hk⟩⟩)
        have e : 2^D.card = 2^(D.erase j).card*2 := by rw [←de,pow_succ]
        exact ⟨by omega,by intro h' he;omega⟩
      exact pureCase b p R D s mix' hj _ _ ((union_comm _ _).trans u)
        ((Nat.add_comm _ _).trans sz.symm) (thin false) (thin true) c (step true)
    exact pureCase b p R D s mix' hj _ _ u sz.symm (thin true) (thin false) a (step false)

