import Cut
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedVariables false
namespace Binary.Tab
variable {X I A : Type} (t : Tab X I A) (R : Finset X) (D : Finset I)

variable (C : Finset A) (o : A → Bool)
theorem average (T : Finset X) (P : Finset A) (f : ℕ) (hp : f < P.card)
    (ht : f < T.card)
    (hd : ∀ x ∈ T, ∀ y ∈ T, ∀ a ∈ P, a ∈ D.image (t.a x) → a ∈ D.image (t.a y) → x=y) :
    ∃ z ∈ T, f ≤ (P \ D.image (t.a z)).card := by
  let g (x : X) := P ∩ D.image (t.a x)
  have dis : (↑T : Set X).PairwiseDisjoint g := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro a ha hb
    exact ne (hd x hx y hy a (mem_inter.mp ha).1 (mem_inter.mp ha).2 (mem_inter.mp hb).2)
  have sub : T.biUnion g ⊆ P := by
    intro a ha
    obtain ⟨x,_,e⟩ := mem_biUnion.mp ha
    exact (mem_inter.mp e).1
  have le := card_le_card sub
  rw [card_biUnion dis] at le
  by_contra! bad
  have low : ∀ x ∈ T, P.card-f+1 ≤ (g x).card := by
    intro x hx
    have := bad x hx
    have := card_sdiff_add_card_inter P (D.image (t.a x))
    unfold g; omega
  have e := (sum_le_sum low).trans le
  simp only [sum_const,nsmul_eq_mul] at e
  have e' := (Nat.mul_le_mul_right (P.card-f+1) ht).trans e
  have q : P.card - f + f = P.card := by omega
  nlinarith [Nat.zero_le (f*(P.card-f))]

theorem shared {x y : X} {j : I} {a : A} (hx : x ∈ R) (hy : y ∈ R)
    (hk : t.k a ∈ D) (ex : t.a x (t.k a)=a) (ey : t.a y (t.k a)=a)
    (ne : j ≠ t.k a) (h : t.clash x y j) : a ∈ t.cross R D C o j := by
  have m := mem_erase.mpr ⟨ne.symm,hk⟩
  rcases t.separates R C o hx hy h with ⟨l,u⟩|⟨l,u⟩
  · exact mem_inter.mpr ⟨ex ▸ t.mem _ _ l m, ey ▸ t.mem _ _ u m⟩
  · exact mem_inter.mpr ⟨ey ▸ t.mem _ _ l m, ex ▸ t.mem _ _ u m⟩

theorem finalCut (h : t.Two R D) (i : I) (hi : i ∈ D) (y : X)
    (sub : C ⊆ t.M R D) (act : 2 ≤ (C.filter (t.act R)).card)
    (sz : (t.part (t.free R D C) i).card < (t.U R C o i).card)
    (bad : ∀ j ∈ D.erase i, (t.cross R D C o j \ D.image (t.a y)).card <
      (t.part (t.free R D C) j).card) :
    ∃ z ∈ t.U R C o i, (t.part (t.free R D C) i).card ≤
      (t.cross R D C o i \ D.image (t.a z)).card := by
  let F := t.free R D C
  let H := F ∪ C.filter (t.act R)
  let g := fun j => t.cross R D C o j \ D.image (t.a y)
  let Q := (D.erase i).biUnion g
  let P := H \ (D.image (t.a y) ∪ Q)
  have hF : F ⊆ t.M R D := fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).1
  have big : F.card + 2 ≤ H.card := by
    have dis : Disjoint F (C.filter (t.act R)) := by
      apply disjoint_left.mpr
      exact fun _ m n => (mem_sdiff.mp (mem_filter.mp m).1).2 (mem_filter.mp n).1
    unfold H; rw [card_union_of_disjoint dis]; omega
  have key : (t.part F i).card < P.card := by
    have cf := t.parts R D F hF
    have cs := sum_erase_add D (fun j => (t.part F j).card) hi
    have l : Q.card ≤ ∑ j ∈ D.erase i, (g j).card := card_biUnion_le
    have b : ∑ j ∈ D.erase i, ((g j).card+1) ≤ ∑ j ∈ D.erase i, (t.part F j).card :=
      sum_le_sum bad
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at b
    change (∑ j ∈ D.erase i, (g j).card) + (D.erase i).card ≤ _ at b
    have e := card_erase_add_one hi
    have d := card_sdiff_add_card_inter H (D.image (t.a y) ∪ Q)
    have m := (card_le_card (show H ∩ (D.image (t.a y) ∪ Q) ⊆ _ from inter_subset_right)).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl))
    dsimp only at cs
    rw [cf] at cs
    unfold P
    omega
  have prop : ∀ a ∈ P, t.k a ∈ D ∧ t.act R a ∧
      ∀ j ∈ D, a ∈ t.cross R D C o j → j=i := by
    intro a ha
    obtain ⟨ah,n⟩ := mem_sdiff.mp ha
    have m : a ∈ t.M R D ∧ t.act R a := by
      rcases mem_union.mp ah with e|e
      · exact ⟨hF e,(mem_filter.mp e).2⟩
      exact ⟨sub (mem_filter.mp e).1,(mem_filter.mp e).2⟩
    refine ⟨(t.get _ _ m.1).1,m.2,?_⟩
    intro j hj c
    apply Classical.byContradiction; intro ne
    exact n (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne,hj⟩,
      mem_sdiff.mpr ⟨c,fun e => n (mem_union_left _ e)⟩⟩))
  have force : ∀ a ∈ P, ∀ x ∈ R, ∀ z ∈ R, x ≠ z → t.a x (t.k a)=a →
      t.a z (t.k a)=a → a ∈ t.cross R D C o i ∧ t.clash x z i := by
    intro a ma x hx z hz ne ex ez
    obtain ⟨j,hj,d,c⟩ := h x hx z hz ne (t.k a)
    have e := t.shared R D C o hx hz (prop a ma).1 ex ez d c
    have := (prop a ma).2.2 j hj e
    subst j; exact ⟨e,c⟩
  have pc : P ⊆ t.cross R D C o i := by
    intro a ma
    obtain ⟨x,hx,z,hz,ex,ez,ne⟩ := (prop a ma).2.1
    exact (force a ma x hx z hz (by rintro rfl;exact ne rfl) ex ez).1
  have uniq : ∀ x ∈ t.U R C o i, ∀ z ∈ t.U R C o i, ∀ a ∈ P,
      a ∈ D.image (t.a x) → a ∈ D.image (t.a z) → x=z := by
    intro x hx z hz a ma ex ez
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ex
    obtain ⟨k,hk,eq⟩ := mem_image.mp ez
    have ek : k=j := by simpa only [t.ka] using congrArg t.k eq
    subst k
    apply Classical.byContradiction; intro ne
    exact (t.cuts R C o i).2.2 x hx z hz (force _ ma x (mem_filter.mp hx).1 z
      (mem_filter.mp hz).1 ne (by rw [t.ka]) (by rw [t.ka]; exact eq)).2
  obtain ⟨z,hz,le⟩ := t.average D _ P _ key sz uniq
  exact ⟨z,hz,le.trans (card_le_card (sdiff_subset_sdiff pc (Subset.refl _)))⟩


theorem normStep (h : t.Two R D) (hn : t.Norm R D) (hr : 1 < R.card) (hd : D.Nonempty)
    (ih : ∀ j ∈ D, ∀ S : Finset X, t.Two S (D.erase j) → t.Bound S (D.erase j)) :
    t.Bound R D := by
  intro C₀ o₀ hc
  obtain ⟨C,p,le,hp,sub,act,priv⟩ := t.optimal R D h hn hr hd C₀ o₀ hc
  obtain ⟨a,ma⟩ := card_pos.mp (show 0 < (C.filter (t.act R)).card by omega)
  obtain ⟨m,ha⟩ := mem_filter.mp ma
  obtain ⟨y,hy,py⟩ := priv a m
  let o := fun b => if b ∈ C then p b else !(t.b y (t.k b))
  have ho : t.Cover R D C o := by
    intro x hx
    obtain ⟨j,hj,e,b⟩ := hp x hx
    exact ⟨j,hj,e,by simp [o,e,b]⟩
  have hi := (t.get R D (sub m)).1
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp hr
  have ok : ∀ j ∈ D, ∀ z ∈ t.U R C o j, (t.part (t.free R D C) j).card ≤
        (t.cross R D C o j \ D.image (t.a z)).card →
        2*(R.card+(t.M R D).card) ≤ 2^D.card+2*C₀.card := by
    intro j hj z hz hjz
    obtain ⟨k,hk,n,_⟩ := h v hv w hw ne j
    have := t.cutBound R D C o hj h ho ⟨k,mem_erase.mpr ⟨n,hk⟩⟩ (ih j hj) hz
    omega
  apply Classical.byContradiction
  intro no
  have bad : ∀ j ∈ D.erase (t.k a), (t.cross R D C o j \ D.image (t.a y)).card <
      (t.part (t.free R D C) j).card := by
    intro j hj
    obtain ⟨n,mj⟩ := mem_erase.mp hj
    have u : y ∈ t.U R C o j := by
      apply mem_filter.mpr
      refine ⟨hy,?_⟩
      by_cases s : t.a y j ∈ C
      · exact Or.inl fun hb => n ((t.ka y j).symm.trans (congrArg t.k (py j mj s (by simpa [o,s] using hb))))
      -- A free active symbol at y must face away from the selected side.
      exact Or.inl (by simp [o,s,t.ka])
    exact lt_of_not_ge fun e => no (ok j mj y u e)
  obtain ⟨z,hz,good⟩ := t.finalCut R D C o h _ hi y sub act
    (t.rightSize R D C o m ha) bad
  exact no (ok _ hi z hz good)


theorem coverBound (h : t.Two R D) : t.Bound R D := by
  generalize he : D.card = n
  induction n using Nat.strong_induction_on generalizing A t R D with
  | h n ih =>
    by_cases hd : D.Nonempty
    · by_cases hr : 1 < R.card
      · apply t.normBound R D
        apply (t.normTab R).normStep R D (t.normTwo R D h) (t.normNorm R D) hr hd
        intro j hj S hs
        exact ih _ (by have := card_erase_add_one hj; omega) _ _ _ hs rfl
      · intro C o hc
        by_cases r : R.Nonempty
        · obtain ⟨x,hx⟩ := r
          obtain ⟨j,hj,m,_⟩ := hc x hx
          have c := card_pos.mpr (show C.Nonempty from ⟨_,m⟩)
          have eq : R = {x} := by
            ext y
            simp only [mem_singleton]
            exact ⟨fun hy => card_le_one.mp (by omega) _ hy _ hx,fun e => e.symm ▸ hx⟩
          have l : (t.M R D).card ≤ D.card := by
            rw [eq]; simp only [M,singleton_biUnion]; exact card_image_le
          obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hd).ne'
          have q := Nat.lt_two_pow_self (n:=k)
          rw [hk,pow_succ]
          omega
        · rw [not_nonempty_iff_eq_empty.mp r]; simp [M]
    · intro C o hc
      have em : R = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨x,hx⟩
        obtain ⟨j,hj,_⟩ := hc x hx
        exact hd ⟨j,hj⟩
      rw [em]; simp [M]
#print axioms coverBound

