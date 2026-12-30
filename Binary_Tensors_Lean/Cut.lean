import Cover
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedVariables false
namespace Binary.Tab
variable {X I A : Type} (t : Tab X I A) (R : Finset X) (D : Finset I)

def Sep (j : I) := ∀ x ∈ R, ∀ y ∈ R, ¬t.clash x y j
def B (S T : Finset X) (j : I) := t.M S (D.erase j) ∩ t.M T (D.erase j)
theorem eraseTwo {S : Finset X} {j : I} (h : t.Two R D)
    (hs : S ⊆ R) (sep : t.Sep S j) : t.Two S (D.erase j) := by
  intro x hx y hy he i
  obtain ⟨l,hl,ne,hc⟩ := h x (hs hx) y (hs hy) he i
  exact ⟨l,mem_erase.mpr ⟨fun e => sep x hx y hy (e ▸ hc),hl⟩,ne,hc⟩

theorem countSplit {S T : Finset X} {j : I} (hu : S ∪ T = R) :
    (t.M S (D.erase j)).card + (t.M T (D.erase j)).card +
    (t.part (t.M R D) j).card = (t.M R D).card + (t.B D S T j).card := by
  let P := t.part (t.M R D) j
  have e : t.M S (D.erase j) ∪ t.M T (D.erase j) = t.M R D \ P := by
    have q : t.M S (D.erase j) ∪ t.M T (D.erase j) = t.M R (D.erase j) := by
      rw [←hu]; ext a; simp [M,or_and_right,exists_or]
    rw [q]
    ext a
    constructor
    · intro m
      obtain ⟨hl,x,hx,he⟩ := t.get _ _ m
      obtain ⟨ne,hd⟩ := mem_erase.mp hl
      exact mem_sdiff.mpr ⟨he ▸ t.mem R D hx hd,fun z => ne (mem_filter.mp z).2⟩
    · intro m
      obtain ⟨m,n⟩ := mem_sdiff.mp m
      obtain ⟨hl,x,hx,he⟩ := t.get _ _ m
      exact he ▸ t.mem R (D.erase j) hx (mem_erase.mpr ⟨fun a => n (mem_filter.mpr ⟨m,a⟩),hl⟩)
  have q := card_union_add_card_inter (t.M S (D.erase j)) (t.M T (D.erase j))
  rw [e] at q
  have g := card_sdiff_add_card_eq_card (show P ⊆ t.M R D from filter_subset _ _)
  dsimp only [P] at g q
  unfold B
  omega

def orient (z : X) (i : I) (a : A) : Bool :=
  if t.k a = i then t.b z i else !(t.b z (t.k a))
theorem anchor {z : X} {i : I} (hz : z ∈ R) (hi : i ∈ D) (h : t.Two R D) :
    t.Cover R D (D.image (t.a z)) (t.orient z i) := by
  intro x hx
  by_cases e : x=z
  · subst x; exact ⟨i,hi,mem_image_of_mem _ hi,by simp [orient,t.ka]⟩
  obtain ⟨l,hl,n,c⟩ := h x hx z hz e i
  refine ⟨l,hl,c.1.symm ▸ mem_image_of_mem (t.a z) hl,?_⟩
  simp only [orient,t.ka,ite_eq_right n]
  exact Bool.eq_not_of_ne c.2
theorem baseBound (h : t.Two R D) (hb : t.Bound R D) (hr : R.Nonempty) (hd : D.Nonempty) :
    2*(R.card+(t.M R D).card) ≤ 2^D.card+2*D.card := by
  obtain ⟨z,hz⟩ := hr
  obtain ⟨i,hi⟩ := hd
  have := hb _ _ (t.anchor R D hz hi h)
  have le : (D.image (t.a z)).card ≤ D.card := card_image_le
  omega

theorem crossCover {S T : Finset X} {j : I} (hs : S ⊆ R) (ht : T ⊆ R)
    (h : t.Two R D) (sep : t.Sep S j) (hd : (D.erase j).Nonempty) {z : X} (hz : z ∈ T) :
    ∃ o, t.Cover S (D.erase j) (t.B D S T j ∩ D.image (t.a z)) o := by
  by_cases m : z ∈ S
  · obtain ⟨i,hi⟩ := hd
    refine ⟨t.orient z i,?_⟩
    intro x hx
    obtain ⟨l,hl,ma,b⟩ := t.anchor _ _ m hi (t.eraseTwo R D h hs sep) x hx
    obtain ⟨k,hk,ek⟩ := mem_image.mp ma
    exact ⟨l,hl,mem_inter.mpr ⟨mem_inter.mpr ⟨t.mem _ _ hx hl,ek ▸ t.mem _ _ hz hk⟩,
      mem_image.mpr ⟨k,(mem_erase.mp hk).2,ek⟩⟩,b⟩
  · refine ⟨fun a => !(t.b z (t.k a)),?_⟩
    intro x hx
    obtain ⟨l,hl,ne,c⟩ := h x (hs hx) z (ht hz) (fun e => m (e ▸ hx)) j
    have hl' := mem_erase.mpr ⟨ne,hl⟩
    refine ⟨l,hl',mem_inter.mpr ⟨mem_inter.mpr ⟨t.mem _ _ hx hl',?_⟩,?_⟩,?_⟩
    · rw [c.1]; exact t.mem _ _ hz hl'
    · rw [c.1]; exact mem_image_of_mem _ hl
    · simpa only [t.ka] using Bool.eq_not_of_ne c.2

variable (C : Finset A) (o : A → Bool)
def free := ((t.M R D) \ C).filter (t.act R)
def dup (a : A) := a ∉ C ∧ ¬t.act R a
def L (j : I) := R.filter fun x => t.b x j = o (t.a x j) ∨ t.dup R C (t.a x j)
def U (j : I) := R.filter fun x => t.b x j ≠ o (t.a x j) ∨ t.dup R C (t.a x j)
theorem cuts (j : I) : t.L R C o j ∪ t.U R C o j = R ∧
    t.Sep (t.L R C o j) j ∧ t.Sep (t.U R C o j) j := by
  constructor
  · ext x; simp only [L,U,mem_union,mem_filter]; tauto
  constructor
  · intro x hx y hy c
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    obtain ⟨h3,h4⟩ := mem_filter.mp hy
    have a := t.active R h1 h3 c
    rw [←c.1] at h4
    exact c.2 ((h2.resolve_right fun r => r.2 a).trans (h4.resolve_right fun r => r.2 a).symm)
  · intro x hx y hy c
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    obtain ⟨h3,h4⟩ := mem_filter.mp hy
    have a := t.active R h1 h3 c
    rw [←c.1] at h4
    exact c.2 ((Bool.eq_not_of_ne (h2.resolve_right fun r => r.2 a)).trans
       (Bool.eq_not_of_ne (h4.resolve_right fun r => r.2 a)).symm)


def cross (j : I) := t.B D (t.L R C o j) (t.U R C o j) j
theorem cutBound {j : I} (hj : j ∈ D) (h : t.Two R D) (hc : t.Cover R D C o)
    (hd : (D.erase j).Nonempty)
    (ih : ∀ S : Finset X, t.Two S (D.erase j) → t.Bound S (D.erase j))
    {z : X} (hz : z ∈ t.U R C o j) :
    2*(R.card+(t.M R D).card+(t.cross R D C o j \ D.image (t.a z)).card) ≤
    2^D.card + 2*(C.card + (t.part (t.free R D C) j).card) := by
  let S := t.L R C o j
  let T := t.U R C o j
  let B' := t.B D S T j
  have hs : S ⊆ R := filter_subset _ _
  have ht : T ⊆ R := filter_subset _ _
  obtain ⟨gu,gs,gt⟩ := t.cuts R C o j
  have cov : t.Cover T (D.erase j) (C \ t.part C j) o := by
    intro x hx
    obtain ⟨l,hl,ha,hb⟩ := hc x (ht hx)
    have ne : l ≠ j := by
      rintro rfl
      exact ((mem_filter.mp hx).2.resolve_right (fun r => r.1 ha)) hb
    exact ⟨l,mem_erase.mpr ⟨ne,hl⟩,mem_sdiff.mpr ⟨ha, fun e =>
      ne ((t.ka x l).symm.trans (mem_filter.mp e).2)⟩, hb⟩
  have coverPart : t.part (t.M R D) j ⊆ (t.part C j ∪ t.part (t.free R D C) j)
      ∪ (S ∩ T).image (fun x => t.a x j) := by
    intro a ha
    obtain ⟨m,e⟩ := mem_filter.mp ha
    by_cases c : a ∈ C
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨c,e⟩))
    by_cases act : t.act R a
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,c⟩,act⟩,e⟩))
    obtain ⟨_,x,hx,ex⟩ := t.get R D m
    rw [e] at ex
    have dup : t.dup R C (t.a x j) := by rw [ex]; exact ⟨c,act⟩
    exact mem_union_right _ (mem_image.mpr ⟨x,mem_inter.mpr
      ⟨mem_filter.mpr ⟨hx,Or.inr dup⟩,mem_filter.mpr ⟨hx,Or.inr dup⟩⟩,ex⟩)
  have le := (card_le_card coverPart).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_image_le))
  obtain ⟨p,hp⟩ := t.crossCover R D hs ht h gs hd hz
  have q1 := ih S (t.eraseTwo R D h hs gs) _ p hp
  have q2 := ih T (t.eraseTwo R D h ht gt) _ o cov
  have q3 := t.countSplit R D (S:=S) (T:=T) (j:=j) gu
  have q4 := card_union_add_card_inter S T
  rw [show S ∪ T = R from gu] at q4
  have q5 := card_sdiff_add_card_eq_card (show t.part C j ⊆ C from filter_subset _ _)
  have q6 := card_sdiff_add_card_inter (t.B D S T j) (D.image (t.a z))
  rw [←card_erase_add_one hj,pow_succ]
  unfold cross
  dsimp only [S,T] at le q1 q2 q3 q4 q6
  omega

theorem activeRight {j : I} {a : A} (e : t.k a = j) (ha : t.act R a) :
    ∃ x ∈ t.U R C o j, t.a x j = a := by
  obtain ⟨x,hx,y,hy,hx',hy',ne⟩ := ha
  rw [e] at hx' hy' ne
  by_cases b : t.b x j = o (t.a x j)
  · exact ⟨y,mem_filter.mpr ⟨hy,Or.inl (by rw [hy',←hx',←b];exact ne.symm)⟩,hy'⟩
  exact ⟨x,mem_filter.mpr ⟨hx,Or.inl b⟩,hx'⟩

theorem rightSize {a : A} (m : a ∈ C) (act : t.act R a) :
    (t.part (t.free R D C) (t.k a)).card+1 ≤ (t.U R C o (t.k a)).card := by
  have s : insert a (t.part (t.free R D C) (t.k a)) ⊆
      (t.U R C o (t.k a)).image (fun x => t.a x (t.k a)) := by
    intro b hb
    apply mem_image.mpr
    rcases mem_insert.mp hb with rfl | mb
    · exact t.activeRight R C o rfl act
    exact t.activeRight R C o (mem_filter.mp mb).2 (mem_filter.mp (mem_filter.mp mb).1).2
  have ne : a ∉ t.part (t.free R D C) (t.k a) :=
    fun e => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp e).1).1).2 m
  have := (card_le_card s).trans card_image_le
  rwa [card_insert_of_notMem ne] at this

theorem separates {x y : X} {j : I} (hx : x ∈ R) (hy : y ∈ R) (c : t.clash x y j) :
    (x ∈ t.L R C o j ∧ y ∈ t.U R C o j) ∨
    (y ∈ t.L R C o j ∧ x ∈ t.U R C o j) := by
  by_cases b : t.b x j = o (t.a x j)
  · exact Or.inl ⟨mem_filter.mpr ⟨hx,Or.inl b⟩,mem_filter.mpr
      ⟨hy,Or.inl (by rw [←c.1,←b]; exact c.2.symm)⟩⟩
  exact Or.inr ⟨mem_filter.mpr ⟨hy,Or.inl (by rw [←c.1,Bool.eq_not_of_ne c.2.symm,Bool.eq_not_of_ne b]; simp)⟩,mem_filter.mpr ⟨hx,Or.inl b⟩⟩

