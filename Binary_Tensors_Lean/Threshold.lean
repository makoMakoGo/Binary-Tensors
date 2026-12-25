import Cube
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedVariables false
namespace Binary.Tab
variable {X I A : Type} (t : Tab X I A) (R : Finset X) (D : Finset I)

def mixed (j : I) := Cube.Mix (fun x => t.a x j) R
def lone (j : I) (x : X) := x ∈ R ∧ ∀ y ∈ R, t.a y j = t.a x j → y = x
theorem cubeBound (h : t.Two R D) {j : I} (hj : j ∈ D) (mix : t.mixed R j) :
    R.card+(D.erase j).card ≤ 2^(D.erase j).card ∧
    (3 ≤ (D.erase j).card → R.card+(D.erase j).card = 2^(D.erase j).card →
      (R.image (fun x => t.a x j)).card = 2 ∧ ∃ x, t.lone R j x) := by
  have th : Cube.Thin t.b R (D.erase j) := by
    intro x hx y hy ne
    obtain ⟨k,hk,n,c⟩ := h x hx y hy ne j
    exact ⟨k,mem_erase.mpr ⟨n,hk⟩,c.2⟩
  have sa : Cube.Safe t.b (fun x => t.a x j) R (D.erase j) := by
    intro x hx y hy e i
    obtain ⟨k,hk,n,c⟩ := h x hx y hy (by rintro rfl;exact e rfl) i
    exact ⟨k,mem_erase.mpr ⟨by rintro rfl;exact e c.1,hk⟩,n,c.2⟩
  obtain ⟨le,bd⟩ := Cube.cubeCut t.b _ R _ th sa mix
  refine ⟨le,?_⟩
  intro d eq
  obtain ⟨a,ha⟩ := bd d eq
  obtain ⟨x,hx⟩ := card_eq_one.mp ha
  have m : x ∈ R ∧ t.a x j ≠ a := mem_filter.mp (show x ∈ R.filter (fun v => t.a v j ≠ a)
    by rw [hx]; simp)
  have only : ∀ y ∈ R, t.a y j ≠ a → y=x := by
    intro y hy n
    have := (mem_filter (p:=fun v => t.a v j ≠ a)).mpr ⟨hy,n⟩
    rwa [hx,mem_singleton] at this
  constructor
  · have sub : R.image (fun y => t.a y j) ⊆ {a,t.a x j} := by
      intro b hb
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      by_cases e : t.a y j = a
      · exact mem_insert.mpr (Or.inl e)
      rw [only y hy e]; simp
    have ub := card_le_card sub
    rw [card_pair m.2.symm] at ub
    obtain ⟨v,hv,w,hw,dif⟩ := mix
    have lb : 1 < (R.image (fun y => t.a y j)).card := one_lt_card.mpr
      ⟨_,mem_image_of_mem _ hv,_,mem_image_of_mem _ hw,dif⟩
    omega
  exact ⟨x,m.1,fun y hy e => only y hy (e.symm ▸ m.2)⟩

theorem alignment (h : t.Two R D) (r : 2^(D.card-1) < R.card+(D.card-1)) :
    ∀ j ∈ D, ∀ x ∈ R, ∀ y ∈ R, t.a x j = t.a y j := by
  intro j hj x hx y hy
  apply Classical.byContradiction; intro ne
  have l := (t.cubeBound R D h hj ⟨x,hx,y,hy,ne⟩).1
  rw [card_erase_of_mem hj] at l; omega

def word (x : X) := D.filter fun k => t.b x k = true
def flip (x : X) (i : I) := D.filter fun k => (if k=i then !(t.b x k) else t.b x k) = true
theorem flipMissing {j i : I} {x : X} (h : t.Two R D)
    (lx : t.lone R j x) (mi : i ∈ D.erase j) :
    t.flip (D.erase j) x i ∉ R.image (t.word (D.erase j)) := by
  intro hm
  obtain ⟨y,hy,e⟩ := mem_image.mp hm
  have bits : ∀ k ∈ D.erase j, t.b y k = if k=i then !(t.b x k) else t.b x k := by
    intro k hk
    have q := Finset.ext_iff.mp e k
    simp only [word,flip,mem_filter,hk,true_and] at q
    exact Bool.eq_iff_iff.mpr q
  have ne : y ≠ x := by
    rintro rfl
    have := bits i mi; simp at this
  obtain ⟨k,hk,n,c⟩ := h y hy x lx.1 ne i
  have d : k ≠ j := by rintro rfl; exact ne (lx.2 y hy c.1)
  exact c.2 ((bits k (mem_erase.mpr ⟨d,hk⟩)).trans (if_neg n))

theorem holes {j : I} {x : X} (h : t.Two R D) (lx : t.lone R j x)
    (eq : R.card+(D.erase j).card = 2^(D.erase j).card) :
    (D.erase j).powerset \ R.image (t.word (D.erase j)) =
      (D.erase j).image (t.flip (D.erase j) x) := by
  let S := D.erase j
  have wi : Set.InjOn (t.word S) ↑R := by
    intro v hv w hw e
    apply Classical.byContradiction; intro ne
    obtain ⟨k,hk,n,c⟩ := h v hv w hw ne j
    have ks : k ∈ S := mem_erase.mpr ⟨n,hk⟩
    have q := Finset.ext_iff.mp e k
    simp only [word,mem_filter,ks,true_and] at q
    exact c.2 (Bool.eq_iff_iff.mpr q)
  have fi : Set.InjOn (t.flip S x) ↑S := by
    intro k hk l hl e
    apply Classical.byContradiction; intro n
    have q := Finset.ext_iff.mp e k
    have m : k ∈ S := hk
    simp only [flip,mem_filter,m,true_and,if_pos rfl,if_neg n] at q
    cases hq : t.b x k <;> simp [hq] at q
  have sub : R.image (t.word S) ⊆ S.powerset := by
    intro v hv
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    exact mem_powerset.mpr (filter_subset _ _)
  symm
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_sdiff.mpr ⟨mem_powerset.mpr (filter_subset _ _),t.flipMissing R D h lx hi⟩
  · change (S.powerset \ R.image (t.word S)).card ≤ (S.image (t.flip S x)).card
    rw [card_sdiff sub,card_powerset,card_image_iff.mpr wi,card_image_iff.mpr fi]
    unfold S; omega


theorem noSecond {j k : I} {x y : X} (h : t.Two R D) (lx : t.lone R j x)
    (ly : t.lone R k y) (mk : k ∈ D.erase j) (d : 2 ≤ (D.erase j).card)
    (eq : R.card+(D.erase j).card = 2^(D.erase j).card) : False := by
  let S := D.erase j
  have hxy : y=x := by
    apply Classical.byContradiction; intro ne
    let z := t.flip S y k
    have sub : z ⊆ S := filter_subset _ _
    have absent : z ∉ R.image (t.word S) := by
      intro m
      obtain ⟨v,hv,e⟩ := mem_image.mp m
      have bit : ∀ i ∈ S, t.b v i = if i=k then !(t.b y i) else t.b y i := by
        intro i hi
        have g := Finset.ext_iff.mp e i
        simp only [z,word,flip,mem_filter,hi,true_and] at g
        exact Bool.eq_iff_iff.mpr g
      have nv : v ≠ y := by rintro rfl;have := bit k mk;simp at this
      obtain ⟨p,hp,n,c⟩ := h v hv y ly.1 nv j
      have pn : p ≠ k := by rintro rfl; exact nv (ly.2 v hv c.1)
      exact c.2 ((bit p (mem_erase.mpr ⟨n,hp⟩)).trans (if_neg pn))
    have m := mem_sdiff.mpr ⟨mem_powerset.mpr sub,absent⟩
    rw [show S.powerset \ R.image (t.word S) = S.image (t.flip S x) from t.holes R D h lx eq] at m
    obtain ⟨i,hi,e⟩ := mem_image.mp m
    obtain ⟨p,hp,n,c⟩ := h y ly.1 x lx.1 ne i
    have pj : p ≠ j := by rintro rfl; exact ne (lx.2 y ly.1 c.1)
    have pk : p ≠ k := by rintro rfl; exact ne (ly.2 x lx.1 c.1.symm).symm
    have ps : p ∈ S := mem_erase.mpr ⟨pj,hp⟩
    have g := Finset.ext_iff.mp e p
    simp only [z,flip,mem_filter,ps,true_and,if_neg n,if_neg pk] at g
    exact c.2 (Bool.eq_iff_iff.mpr g.symm)
  subst y
  obtain ⟨l,ml⟩ := card_pos.mp (show 0 < (S.erase k).card by
    have e := card_erase_add_one (show k ∈ S from mk); unfold S at *;omega)
  obtain ⟨lk,ls⟩ := mem_erase.mp ml
  let z := S.filter fun i => (if i=k ∨ i=l then !(t.b x i) else t.b x i)=true
  have sub : z ⊆ S := filter_subset _ _
  have absent : z ∉ R.image (t.word S) := by
    intro m
    obtain ⟨v,hv,e⟩ := mem_image.mp m
    have bit : ∀ i ∈ S, t.b v i = if i=k ∨ i=l then !(t.b x i) else t.b x i := by
      intro i hi
      have g := Finset.ext_iff.mp e i
      simp only [z,word,mem_filter,hi,true_and] at g
      exact Bool.eq_iff_iff.mpr g
    have nv : v ≠ x := by rintro rfl;have := bit k mk;simp at this
    obtain ⟨p,hp,n,c⟩ := h v hv x lx.1 nv l
    have pj : p ≠ j := by rintro rfl; exact nv (lx.2 v hv c.1)
    have pk : p ≠ k := by rintro rfl; exact nv (ly.2 v hv c.1)
    exact c.2 ((bit p (mem_erase.mpr ⟨pj,hp⟩)).trans (if_neg (by simp [pk,n])))
  have m := mem_sdiff.mpr ⟨mem_powerset.mpr sub,absent⟩
  rw [show S.powerset \ R.image (t.word S) = S.image (t.flip S x) from t.holes R D h lx eq] at m
  obtain ⟨i,hi,e⟩ := mem_image.mp m
  by_cases ik : k=i
  · subst i
    have g := Finset.ext_iff.mp e l
    cases u : t.b x l <;> simp [z,flip,ls,lk,u] at g
  have g := Finset.ext_iff.mp e k
  have ks : k ∈ S := mk
  cases u : t.b x k <;> simp [z,flip,ks,ik,u] at g

theorem boundary (h : t.Two R D) (hd : 4 ≤ D.card)
    (eq : R.card+(D.card-1) = 2^(D.card-1)) {j : I} (hj : j ∈ D) (m : t.mixed R j) :
    (R.image (fun x => t.a x j)).card = 2 ∧ (∃ x, t.lone R j x) ∧
      ∀ k ∈ D, k ≠ j → ¬t.mixed R k := by
  obtain ⟨c,x,lx⟩ := (t.cubeBound R D h hj m).2 (by rw [card_erase_of_mem hj];omega)
    (by rwa [card_erase_of_mem hj])
  refine ⟨c,⟨x,lx⟩,?_⟩
  intro k hk n mk
  obtain ⟨_,y,ly⟩ := (t.cubeBound R D h hk mk).2 (by rw [card_erase_of_mem hk];omega)
    (by rwa [card_erase_of_mem hk])
  exact t.noSecond R D h lx ly (mem_erase.mpr ⟨n,hk⟩)
    (by rw [card_erase_of_mem hj];omega) (by rwa [card_erase_of_mem hj])

#print axioms alignment
#print axioms boundary

