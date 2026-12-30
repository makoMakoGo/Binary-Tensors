import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedVariables false

namespace Binary
variable {X I A : Type}
structure Tab (X I A : Type) where
  k : A → I
  a : X → I → A
  b : X → I → Bool
  ka : ∀ x j, k (a x j) = j
namespace Tab
variable (t : Tab X I A) (R : Finset X) (D : Finset I)
def M := R.biUnion fun x => D.image (t.a x)
def clash (x y : X) (i : I) := t.a x i = t.a y i ∧ t.b x i ≠ t.b y i
def Two := ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∀ i : I, ∃ j ∈ D, j ≠ i ∧ t.clash x y j
def Cover (C : Finset A) (o : A → Bool) :=
  ∀ x ∈ R, ∃ j ∈ D, t.a x j ∈ C ∧ t.b x j = o (t.a x j)
def act (a : A) := ∃ x ∈ R, ∃ y ∈ R, t.a x (t.k a) = a ∧ t.a y (t.k a) = a ∧
  t.b x (t.k a) ≠ t.b y (t.k a)
def Norm := ∀ x ∈ R, ∀ y ∈ R, ∀ j ∈ D, t.a x j = t.a y j →
  ¬ t.act R (t.a x j) → x = y
def Bound := ∀ C o, t.Cover R D C o → 2*(R.card+(t.M R D).card) ≤ 2^D.card+2*C.card
def part (S : Finset A) (i : I) := S.filter fun a => t.k a = i

theorem mem {x j} (hx : x ∈ R) (hj : j ∈ D) : t.a x j ∈ t.M R D :=
  mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hj⟩
theorem get {a} (ha : a ∈ t.M R D) : t.k a ∈ D ∧ ∃ x ∈ R, t.a x (t.k a) = a := by
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  rw [t.ka]; exact ⟨hj,x,hx,rfl⟩
theorem active {x y j} (hx : x ∈ R) (hy : y ∈ R) (h : t.clash x y j) :
    t.act R (t.a x j) := by
  refine ⟨x,hx,y,hy,?_⟩
  rw [t.ka]; exact ⟨rfl,h.1.symm,h.2⟩
theorem uniq {x i j} (h : t.a x i = t.a x j) : i=j := by
  simpa only [t.ka] using congrArg t.k h
theorem parts (S : Finset A) (hs : S ⊆ t.M R D) :
    ∑ j ∈ D, (t.part S j).card = S.card := by
  simpa [part] using sum_fiberwise_of_maps_to (s:=S) (t:=D) (g:=t.k)
    (fun _ h => (t.get R D (hs h)).1) (fun _ => (1:ℕ))

-- Refine every inactive symbol into private copies, keeping all active labels.
def normTab : Tab X I (A × Option X) where
  k a := t.k a.1
  a x j := (t.a x j,if t.act R (t.a x j) then none else some x)
  b := t.b
  ka := t.ka
theorem normTwo (h : t.Two R D) : (t.normTab R).Two R D := by
  intro x hx y hy ne i
  obtain ⟨j,hj,hji,hc⟩ := h x hx y hy ne i
  have ha := t.active R hx hy hc
  refine ⟨j,hj,hji,?_,hc.2⟩
  simp only [normTab, ←hc.1, ite_eq_left ha]
theorem normNorm : (t.normTab R).Norm R D := by
  intro x hx y hy j hj he hi
  have eq : t.a x j = t.a y j := congrArg Prod.fst he
  by_cases ha : t.act R (t.a x j)
  · exfalso
    apply hi
    have hact := ha
    obtain ⟨v,hv,w,hw,hh⟩ := ha
    rw [t.ka] at hh
    refine ⟨v,hv,w,hw,?_⟩
    simp only [normTab,t.ka,hh.1,hh.2.1,hh.2.2,ite_eq_left hact,ne_eq,not_false_eq_true,and_self]
  · simpa [normTab,←eq,ha] using he
theorem normBound (h : (t.normTab R).Bound R D) : t.Bound R D := by
  intro C o hc
  let L := (t.normTab R).M R D
  let Q := L.filter fun a => a.1 ∈ C
  have cov : (t.normTab R).Cover R D Q (fun a => o a.1) := by
    intro x hx
    obtain ⟨j,hj,ha,hb⟩ := hc x hx
    exact ⟨j,hj,mem_filter.mpr ⟨(t.normTab R).mem R D hx hj,ha⟩,hb⟩
  have sub : t.M R D \ C ⊆ (L \ Q).image Prod.fst := by
    intro a ha
    obtain ⟨hm,hn⟩ := mem_sdiff.mp ha
    obtain ⟨hj,x,hx,he⟩ := t.get R D hm
    refine mem_image.mpr ⟨(t.normTab R).a x (t.k a),mem_sdiff.mpr
      ⟨(t.normTab R).mem R D hx hj,fun z => hn ?_⟩,he⟩
    have ht : t.a x (t.k a) ∈ C := (mem_filter.mp z).2
    exact he ▸ ht
  have h1 := (card_le_card sub).trans card_image_le
  have h2 := card_sdiff_add_card_eq_card (show Q ⊆ L from filter_subset _ _)
  have h3 := card_sdiff_add_card_inter (t.M R D) C
  have h4 := card_le_card (show t.M R D ∩ C ⊆ C from inter_subset_right)
  have h5 : 2*(R.card+L.card) ≤ _ := h _ _ cov
  omega


theorem optimal (h : t.Two R D) (hn : t.Norm R D)
    (hr : 1 < R.card) (hd : D.Nonempty) (C₀ : Finset A) (o₀ : A → Bool)
    (hc : t.Cover R D C₀ o₀) :
    ∃ (C : Finset A) (o : A → Bool), C.card ≤ C₀.card ∧ t.Cover R D C o ∧ C ⊆ t.M R D ∧
    2 ≤ (C.filter (t.act R)).card ∧
    ∀ a ∈ C, ∃ x ∈ R, ∀ j ∈ D, t.a x j ∈ C → t.b x j = o (t.a x j) → t.a x j = a := by
  let good (C : Finset A) := ∃ o, t.Cover R D C o
  have ex : ∃ n, ∃ C : Finset A, C.card = n ∧ good C := ⟨_,C₀,rfl,o₀,hc⟩
  let n := Nat.find ex
  have lo : ∀ C : Finset A, good C → n ≤ C.card := fun C hg => Nat.find_min' ex ⟨C,rfl,hg⟩
  have ex' : ∃ m, ∃ C : Finset A, C.card = n ∧ good C ∧
      (C.filter fun a => ¬t.act R a).card = m := by
    obtain ⟨C,he,hg⟩ := Nat.find_spec ex
    exact ⟨_,C,he,hg,rfl⟩
  obtain ⟨C,he,⟨o,ho⟩,hm⟩ := Nat.find_spec ex'
  have priv : ∀ a ∈ C, ∃ x ∈ R, ∀ j ∈ D, t.a x j ∈ C → t.b x j = o (t.a x j) → t.a x j = a := by
    intro a ha
    by_contra hh
    push Not at hh
    have small : good (C.erase a) := by
      refine ⟨o,?_⟩
      intro x hx
      obtain ⟨j,hj,hm',hb,hne⟩ := hh x hx
      exact ⟨j,hj,mem_erase.mpr ⟨hne,hm'⟩,hb⟩
    have := lo _ small
    have := card_erase_add_one ha
    omega
  have sub : C ⊆ t.M R D := by
    intro a ha
    obtain ⟨x,hx,hp⟩ := priv a ha
    obtain ⟨j,hj,hc',hb⟩ := ho x hx
    exact hp j hj hc' hb ▸ t.mem R D hx hj
  refine ⟨C,o,he.le.trans (lo _ ⟨o₀,hc⟩),ho,sub,?_,priv⟩
  by_contra! bad
  have sm := card_le_one.mp (show (C.filter (t.act R)).card ≤ 1 by omega)
  have inact : ∃ a ∈ C, ¬t.act R a := by
    by_contra! allact
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < R.card by omega)
    obtain ⟨j,hj,hc',hb⟩ := ho x hx
    obtain ⟨v,hv,w,hw,hv',hw',hne⟩ := allact _ hc'
    rw [t.ka] at hv' hw' hne
    have forced : ∀ z ∈ R, t.a z j = t.a x j → t.b z j = o (t.a x j) := by
      intro z hz _
      obtain ⟨k,hk,hk',hb'⟩ := ho z hz
      have e := sm _ (mem_filter.mpr ⟨hk',allact _ hk'⟩) _ (mem_filter.mpr ⟨hc',allact _ hc'⟩)
      have ek : k=j := by simpa only [t.ka] using congrArg t.k e
      subst k; rw [hb', e]
    exact hne ((forced v hv hv').trans (forced w hw hw').symm)
  obtain ⟨a,ha,hia⟩ := inact
  obtain ⟨hj,x,hx,ea⟩ := t.get R D (sub ha)
  obtain ⟨y,hy,ne⟩ : ∃ y ∈ R, x ≠ y := by
    by_contra heq
    push Not at heq
    have : R.card ≤ 1 := card_le_one.mpr (fun v hv w hw => (heq v hv).symm.trans (heq w hw))
    omega
  obtain ⟨j,hj',_,h1⟩ := h x hx y hy ne hd.choose
  obtain ⟨k,hk,hkj,h2⟩ := h x hx y hy ne j
  obtain ⟨l,hl,al,fl⟩ : ∃ l ∈ D, t.act R (t.a x l) ∧ t.a x l ∉ C := by
    by_cases m : t.a x j ∈ C
    · refine ⟨k,hk,t.active R hx hy h2,fun m' => hkj (t.uniq (sm _
        (mem_filter.mpr ⟨m',t.active R hx hy h2⟩) _ (mem_filter.mpr ⟨m,t.active R hx hy h1⟩)))⟩
    · exact ⟨j,hj',t.active R hx hy h1,m⟩
  let B := insert (t.a x l) (C.erase a)
  have be : B.card = n := by
    unfold B
    rw [card_insert_of_notMem (fun e => fl (mem_erase.mp e).2),
      card_erase_add_one ha,he]
  have bg : good B := by
    refine ⟨fun b => if b=t.a x l then t.b x l else o b,?_⟩
    intro z hz
    obtain ⟨p,hp,mc,bb⟩ := ho z hz
    by_cases e : t.a z p = a
    · have ep : p=t.k a := by rw [←e,t.ka]
      subst p
      have ez := hn z hz x hx _ hj (e.trans ea.symm) (by rwa [e])
      subst z
      exact ⟨l,hl,mem_insert_self _ _,by simp⟩
    · exact ⟨p,hp,mem_insert_of_mem (mem_erase.mpr ⟨e,mc⟩),
        by simp only [ite_eq_right (show t.a z p ≠ t.a x l from fun e' => fl (e' ▸ mc))]; exact bb⟩
  have lt : (B.filter fun u => ¬t.act R u) ⊂ C.filter fun u => ¬t.act R u := by
    refine ⟨?_,fun s => ?_⟩
    · intro b hb
      obtain ⟨e,na⟩ := mem_filter.mp hb
      rcases mem_insert.mp e with rfl | m
      · exact (na al).elim
      exact mem_filter.mpr ⟨(mem_erase.mp m).2,na⟩
    · have := (mem_filter.mp (s (mem_filter.mpr ⟨ha,hia⟩))).1
      rcases mem_insert.mp this with e | m
      · exact hia (e.symm ▸ al)
      exact (mem_erase.mp m).1 rfl
  have := Nat.find_min' ex' ⟨B,be,bg,rfl⟩
  have hh := card_lt_card lt
  omega

