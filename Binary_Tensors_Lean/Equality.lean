import Induction
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedVariables false
namespace Binary.Tab
variable {X I A : Type} (t : Tab X I A) (R : Finset X) (D : Finset I)

theorem forced (h : t.Two R D) (eq : 2*(R.card + (t.M R D).card) = 2^D.card + 2*D.card)
    {x : X} (hx : x ∈ R) {p q : I} (hp : p ∈ D) (hq : q ∈ D) (ne : p ≠ q) :
    ∃ y ∈ R, t.clash y x p ∧ t.clash y x q := by
  apply Classical.byContradiction
  intro no
  have cv : t.Cover R D ((D.erase q).image (t.a x)) (t.orient x p) := by
    intro y hy
    by_cases e : y=x
    · subst y; exact ⟨p,hp,mem_image_of_mem _ (mem_erase.mpr ⟨ne,hp⟩),by simp [orient,t.ka]⟩
    have out : ∃ l ∈ D, l ≠ p ∧ l ≠ q ∧ t.clash y x l := by
      obtain ⟨l,hl,np,c⟩ := h y hy x hx e p
      by_cases nq : l=q
      · subst l
        obtain ⟨k,hk,nq',c'⟩ := h y hy x hx e q
        exact ⟨k,hk,fun a => no ⟨y,hy,a ▸ c',c⟩,nq',c'⟩
      exact ⟨l,hl,np,nq,c⟩
    obtain ⟨l,hl,np,nq,c⟩ := out
    refine ⟨l,hl,?_,?_⟩
    · rw [c.1]; exact mem_image_of_mem _ (mem_erase.mpr ⟨nq,hl⟩)
    simp only [orient,t.ka,ite_eq_right np]; exact Bool.eq_not_of_ne c.2
  have := t.coverBound R D h _ _ cv
  have := card_erase_add_one hq
  have : ((D.erase q).image (t.a x)).card ≤ (D.erase q).card := card_image_le
  omega

theorem minPart (hr : R.Nonempty) : D.card ≤ (t.M R D).card := by
  obtain ⟨x,hx⟩ := hr
  apply card_le_card_of_injOn (t.a x)
  · intro i hi; exact t.mem R D hx hi
  · intro i _ j _ e; exact t.uniq e

theorem eqSplit (h : t.Two R D) (hr : R.Nonempty) (hd : 2 ≤ D.card)
    (eq : 2*(R.card + (t.M R D).card) = 2^D.card + 2*D.card) {j : I} (hj : j ∈ D) :
    (t.M R D).card + 2 ≤ D.card + 2*(t.part (t.M R D) j).card := by
  let S := R.filter fun x => t.b x j = true
  let T := R.filter fun x => t.b x j = false
  have hu : S ∪ T = R := by ext x; simp [S,T]; cases t.b x j <;> simp
  have hs : S ⊆ R := filter_subset _ _
  have ht : T ⊆ R := filter_subset _ _
  have dis : Disjoint S T := by
    apply disjoint_left.mpr
    intro x hx mt
    have e : true = false := (mem_filter.mp hx).2.symm.trans (mem_filter.mp mt).2
    cases e
  have e := card_erase_add_one hj
  have nd : (D.erase j).Nonempty := card_pos.mp (by omega)
  have both : ∀ x ∈ R, ∀ p ∈ D.erase j, t.a x p ∈ t.M S (D.erase j) ∧
      t.a x p ∈ t.M T (D.erase j) := by
    intro x hx p hp
    obtain ⟨n,m⟩ := mem_erase.mp hp
    obtain ⟨y,hy,c1,c2⟩ := t.forced R D h eq hx m hj n
    have yn := Bool.eq_not_of_ne c2.2
    have ys : ∀ Z : Finset X, y ∈ Z → t.a x p ∈ t.M Z (D.erase j) :=
      fun Z my => c1.1 ▸ t.mem _ _ my hp
    cases b : t.b x j with
    | true => exact ⟨t.mem _ _ (mem_filter.mpr ⟨hx,b⟩) hp,
        ys T (mem_filter.mpr ⟨hy,by simp [yn,b]⟩)⟩
    | false => exact ⟨ys S (mem_filter.mpr ⟨hy,by simp [yn,b]⟩),
        t.mem _ _ (mem_filter.mpr ⟨hx,b⟩) hp⟩
  have lower : ∀ Z : Finset X, (Z=S ∨ Z=T) →
      2*((t.M R D).card + Z.card) ≤ 2^(D.erase j).card +
         2*((D.erase j).card + (t.part (t.M R D) j).card) := by
    intro Z hz
    have sub : Z ⊆ R := hz.elim (fun a => a.symm ▸ hs) (fun a => a.symm ▸ ht)
    have sep : t.Sep Z j := by
      intro x hx y hy c
      apply c.2
      rcases hz with rfl|rfl <;> exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have two := t.eraseTwo R D h sub sep
    have inc : t.M R D ⊆ t.M Z (D.erase j) ∪ t.part (t.M R D) j := by
      intro a ha
      obtain ⟨hk,x,hx,ex⟩ := t.get _ _ ha
      by_cases n : t.k a=j
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,n⟩)
      have b := both x hx _ (mem_erase.mpr ⟨n,hk⟩)
      rw [ex] at b
      exact mem_union_left _ (hz.elim (fun r => r.symm ▸ b.1) (fun r => r.symm ▸ b.2))
    have ne : Z.Nonempty := by
      obtain ⟨x,hx⟩ := hr
      obtain ⟨p,hp⟩ := nd
      have b := both x hx p hp
      have m : t.a x p ∈ t.M Z (D.erase j) :=
        hz.elim (fun r => r.symm ▸ b.1) (fun r => r.symm ▸ b.2)
      obtain ⟨z,hz,_⟩ := mem_biUnion.mp m
      exact ⟨z,hz⟩
    have := (card_le_card inc).trans (card_union_le _ _)
    have := t.baseBound _ _ two (t.coverBound _ _ two) ne nd
    omega
  have u := lower S (Or.inl rfl)
  have v := lower T (Or.inr rfl)
  have w := card_union_of_disjoint dis
  rw [hu] at w
  have p : 2^D.card = 2^(D.erase j).card*2 := by rw [←e,pow_succ]
  omega


theorem componentBound (h : t.Two R D) (hr : R.Nonempty) (hd : 2 ≤ D.card) :
    R.card + (t.M R D).card ≤ 2^(D.card-1) + D.card ∧
    (R.card + (t.M R D).card = 2^(D.card-1) + D.card ↔ R.card = 2^(D.card-1)) := by
  have nd := card_pos.mp (show 0 < D.card by omega)
  have ub := t.baseBound R D h (t.coverBound R D h) hr nd
  have lb := t.minPart R D hr
  have p : 2^D.card = 2^(D.card-1)*2 := by
    rw [←pow_succ,Nat.sub_add_cancel (show 1 ≤ D.card by omega)]
  refine ⟨by omega,⟨?_,by omega⟩⟩
  intro eq
  have e : 2*(R.card + (t.M R D).card) = 2^D.card + 2*D.card := by omega
  by_cases d2 : D.card=2
  · obtain ⟨i,hi,j,hj,n⟩ := one_lt_card.mp hd
    obtain ⟨x,hx⟩ := hr
    obtain ⟨y,hy,c,_⟩ := t.forced R D h e hx hi hj n
    have two := (one_lt_card (s:=R)).mpr ⟨y,hy,x,hx,fun a => c.2 (by rw [a])⟩
    rw [d2] at ub ⊢; simp at ub ⊢; omega
  have tot := sum_le_sum (s:=D) (fun j hj => t.eqSplit R D h hr hd e hj)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, two_mul,
    t.parts R D _ (Subset.refl _)] at tot
  have l : (t.M R D).card ≤ D.card := by
    apply le_of_not_gt
    intro bad
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le bad
    rw [hk] at tot
    have dg : 3 ≤ D.card := by omega
    nlinarith [Nat.mul_le_mul_right k dg]
  omega

end Binary.Tab

namespace Binary
variable {X I : Type}
def connectedSet (G : I → X → X → Prop) (j : I) (x : X) :=
  {y | Relation.ReflTransGen (G j) x y}
def graphTable (G : I → X → X → Prop) (b : X → I → Bool) : Tab X I (I × Set X) where
  k := Prod.fst
  a x j := (j,connectedSet G j x)
  b := b
  ka := fun _ _ => rfl

theorem Conjecture413 (R : Finset X) (D : Finset I) (G : I → X → X → Prop)
    (hr : R.Nonempty) (hd : 2 ≤ D.card)
    (sym : ∀ j ∈ D, ∀ x y, G j x y → G j y x)
    (bip : ∃ b : X → I → Bool, ∀ j ∈ D, ∀ x y, G j x y → b x j ≠ b y j)
    (twice : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∃ i ∈ D, ∃ j ∈ D, i ≠ j ∧ G i x y ∧ G j x y) :
    let M := ∑ j ∈ D, (R.image (connectedSet G j)).card
    R.card + M ≤ 2^(D.card-1) + D.card ∧
    (R.card + M = 2^(D.card-1) + D.card ↔ R.card = 2^(D.card-1)) := by
  obtain ⟨b,hb⟩ := bip
  let t := graphTable G b
  have edge : ∀ i ∈ D, ∀ x y, G i x y → t.clash x y i := by
    intro i hi x y xy
    refine ⟨?_,hb i hi x y xy⟩
    have e : connectedSet G i x = connectedSet G i y := by
      ext z
      exact ⟨fun p => (Relation.ReflTransGen.single (sym i hi x y xy)).trans p,
        fun p => (Relation.ReflTransGen.single xy).trans p⟩
    exact congrArg (fun s => (i,s)) e
  have h : t.Two R D := by
    intro x hx y hy ne k
    obtain ⟨i,hi,j,hj,n,ei,ej⟩ := twice x hx y hy ne
    by_cases a : i=k
    · subst k; exact ⟨j,hj,n.symm,edge j hj x y ej⟩
    exact ⟨i,hi,a,edge i hi x y ei⟩
  have count : ∑ j ∈ D, (R.image (connectedSet G j)).card = (t.M R D).card := by
    refine Eq.trans ?_ (t.parts R D _ (Subset.refl _))
    apply sum_congr rfl
    intro j hj
    have e : t.part (t.M R D) j = (R.image (connectedSet G j)).image (Prod.mk j) := by
      ext a
      constructor
      · intro m
        obtain ⟨ma,q⟩ := mem_filter.mp m
        obtain ⟨_,x,hx,ex⟩ := t.get R D ma
        rw [q] at ex
        exact mem_image.mpr ⟨_,mem_image_of_mem _ hx,ex⟩
      · intro m
        obtain ⟨s,hs,rfl⟩ := mem_image.mp m
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
        exact mem_filter.mpr ⟨t.mem R D hx hj,rfl⟩
    rw [e]; symm; apply card_image_iff.mpr; intro a _ c _ he; exact congrArg Prod.snd he
  dsimp only
  rw [count]
  exact t.componentBound R D h hr hd
#print axioms Conjecture413

