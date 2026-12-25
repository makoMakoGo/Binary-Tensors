import Threshold
import Mathlib.Tactic.NormNum
open Finset Binary
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
namespace Sharp
variable {I : Type} [DecidableEq I]
def cols (S : Finset I) := insert none (S.image some)
def words (S : Finset I) := S.powerset \ (S.image fun i => ({i} : Finset I))
def label (special : Bool) (x : Finset I) (j : Option I) := (j, special && decide (j=none ∧ x=∅))
def bit (x : Finset I) : Option I → Bool
  | none => decide (x.card % 2 = 1)
  | some i => decide (i ∈ x)
def t (special : Bool) : Tab (Finset I) (Option I) (Option I × Bool) where
  k := Prod.fst
  a := label special
  b := bit
  ka := fun _ _ => rfl

variable (S : Finset I)
theorem colSize : (cols S).card = S.card+1 := by
  unfold cols
  rw [card_insert_of_not_mem (by simp),card_image_of_injective _ (by intro i j e;exact Option.some.inj e)]
theorem wordSize : (words S).card + S.card = 2^S.card := by
  have sub : (S.image (fun i => ({i} : Finset I))) ⊆ S.powerset := by
    intro a ha
    obtain ⟨i,m,rfl⟩ := mem_image.mp ha
    simp [m]
  have e := card_sdiff_add_card_eq_card sub
  rw [card_image_of_injective _ (by intro i k he;simpa using he),card_powerset] at e
  exact e
theorem diff {x y : Finset I} (hx : x ⊆ S) (hy : y ⊆ S) (ne : x ≠ y) :
    ∃ i ∈ S, decide (i ∈ x) ≠ decide (i ∈ y) := by
  apply Classical.byContradiction; intro no
  apply ne;ext i
  by_cases n : i ∈ S
  · have e : decide (i ∈ x) = decide (i ∈ y) :=
      Classical.byContradiction fun u => no ⟨i,n,u⟩
    simpa using e
  simp [show i ∉ x from fun a => n (hx a),show i ∉ y from fun a => n (hy a)]

theorem double (s : Bool) (R : Finset (Finset I)) (sub : R ⊆ S.powerset)
    (req : s=true → R ⊆ words S) : (t s).Two R (cols S) := by
  intro x hx y hy ne j
  have xs := mem_powerset.mp (sub hx)
  have ys := mem_powerset.mp (sub hy)
  obtain ⟨i,hi,di⟩ := diff S xs ys ne
  by_cases n : some i = j
  · subst j
    by_cases a : ∃ k ∈ S, k ≠ i ∧ decide (k ∈ x) ≠ decide (k ∈ y)
    · obtain ⟨k,hk,kn,df⟩ := a
      exact ⟨some k,by simp [cols,hk],by simp [kn],by simp [t,label],df⟩
    push_neg at a
    have eq : x.erase i = y.erase i := by
      ext k
      by_cases u : k ∈ S
      · by_cases ki : k=i
        · simp [ki]
        have iff : k ∈ x ↔ k ∈ y := by simpa using a k u ki
        simp [ki,iff]
      simp [show k ∉ x from fun m => u (xs m),show k ∉ y from fun m => u (ys m)]
    have dist : x.card+1=y.card ∨ y.card+1=x.card := by
      by_cases a : i ∈ x <;> by_cases b : i ∈ y
      · simp [a,b] at di
      · rw [erase_eq_of_not_mem b] at eq
        exact Or.inr (by rw [←eq,card_erase_add_one a])
      · rw [erase_eq_of_not_mem a] at eq
        exact Or.inl (by rw [eq,card_erase_add_one b])
      simp [a,b] at di
    refine ⟨none,by simp [cols],by simp,?_,?_⟩
    · cases s
      · simp [t,label]
      have ns : ∀ v ∈ R, v.card ≠ 1 := by
        intro v mv cv
        obtain ⟨l,rfl⟩ := card_eq_one.mp cv
        have vs := mem_powerset.mp (sub mv)
        exact (mem_sdiff.mp (req rfl mv)).2 (mem_image_of_mem _ (vs (mem_singleton_self _)))
      have n1 := ns x hx
      have n2 := ns y hy
      have e1 : x ≠ ∅ := by intro e;rw [e,card_empty] at dist;omega
      have e2 : y ≠ ∅ := by intro e;rw [e,card_empty] at dist;omega
      simp [t,label,e1,e2]
    simp [t,bit];omega
  exact ⟨some i,by simp [cols,hi],n,by simp [t,label],di⟩

theorem sharp (d : 2 ≤ S.card) :
    (t true).Two (words S) (cols S) ∧ (t true).mixed (words S) none ∧
    (words S).card + ((cols S).card-1) = 2^((cols S).card-1) := by
  refine ⟨double S true _ (sdiff_subset) (fun _ => Subset.refl _),?_,by simpa [colSize] using wordSize S⟩
  have sn : S ≠ ∅ := card_pos.mp (by omega : 0 < S.card) |>.ne_empty
  have m : S ∈ words S := by
    refine mem_sdiff.mpr ⟨mem_powerset.mpr (Subset.refl _),?_⟩
    intro ha
    obtain ⟨i,_,e⟩ := mem_image.mp ha
    rw [←e,card_singleton] at d;omega
  exact ⟨∅,by simp [words],S,m,by simp [t,label,sn]⟩
#print axioms sharp


theorem attain (n : ℕ) (pos : 1 ≤ n) (le : n ≤ 2^S.card) :
    ∃ R, (t false).Two R (cols S) ∧ R.card=n ∧ ((t false).M R (cols S)).card=(cols S).card := by
  obtain ⟨R,hr,cr⟩ := exists_subset_card_eq (s:=S.powerset) (n:=n) (by rwa [card_powerset])
  refine ⟨R,double S false R hr (by simp),cr,?_⟩
  have rn := card_pos.mp (show 0 < R.card by omega)
  apply le_antisymm _ ((t false).minPart R _ rn)
  have sub : (t false).M R (cols S) ⊆ (cols S).image (fun i => (i,false)) := by
    intro a ma
    obtain ⟨hi,x,_,e⟩ := (t false).get _ _ ma
    refine mem_image.mpr ⟨_,hi,?_⟩
    simpa [t,label] using e
  exact (card_le_card sub).trans card_image_le

theorem topTwoCounts (d n : ℕ) (hd : 3 ≤ d) (hn : n=2^(d-1) ∨ n+1=2^(d-1)) :
    (∀ {X J A : Type} (u : Tab X J A) (R : Finset X) (D : Finset J),
       u.Two R D → R.Nonempty → D.card=d → R.card≤n →
       R.card+(u.M R D).card ≤ n+d) ∧
    ∃ (R : Finset (Finset ℕ)) (D : Finset (Option ℕ)), D.card=d ∧ R.card=n ∧
       (t false).Two R D ∧ R.card+((t false).M R D).card=n+d := by
  constructor
  · intro X J A u R D h r e b
    obtain ⟨le,eq⟩ := u.componentBound R D h r (by omega)
    rw [e] at le eq
    omega
  have low : 2 ≤ 2^(d-1) := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ d-1 by omega)
  obtain ⟨R,h,c,e⟩ := attain (range (d-1)) n (by omega) (by rw [card_range];omega)
  have dim : (cols (range (d-1))).card=d := by rw [colSize,card_range];omega
  exact ⟨R,_,dim,c,h,by rw [c,e,dim]⟩
#print axioms topTwoCounts

