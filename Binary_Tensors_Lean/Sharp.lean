import Threshold
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
namespace Sharp
variable {I : Type} [DecidableEq I]
def cols (S : Finset I) := insert none (S.image some)
def bit (x : Finset I) : Option I → Bool
  | none => decide (x.card % 2 = 1)
  | some i => decide (i ∈ x)
variable (S : Finset I)
theorem colSize : (cols S).card = S.card+1 := by
  unfold cols
  rw [card_insert_of_notMem (by simp),card_image_of_injective _ (by intro i j e;exact Option.some.inj e)]
theorem diff {x y : Finset I} (hx : x ⊆ S) (hy : y ⊆ S) (ne : x ≠ y) :
    ∃ i ∈ S, decide (i ∈ x) ≠ decide (i ∈ y) := by
  apply Classical.byContradiction; intro no
  apply ne;ext i
  by_cases n : i ∈ S
  · have e : decide (i ∈ x) = decide (i ∈ y) :=
      Classical.byContradiction fun u => no ⟨i,n,u⟩
    simpa using e
  simp [show i ∉ x from fun a => n (hx a),show i ∉ y from fun a => n (hy a)]

theorem double (R : Finset (Finset I)) (sub : R ⊆ S.powerset) :
    ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ∀ j : Option I,
      ∃ i ∈ cols S, i ≠ j ∧ bit x i ≠ bit y i := by
  intro x hx y hy ne j
  have xs := mem_powerset.mp (sub hx)
  have ys := mem_powerset.mp (sub hy)
  obtain ⟨i,hi,di⟩ := diff S xs ys ne
  by_cases n : some i = j
  · subst j
    by_cases a : ∃ k ∈ S, k ≠ i ∧ decide (k ∈ x) ≠ decide (k ∈ y)
    · obtain ⟨k,hk,kn,df⟩ := a
      exact ⟨some k,by simp [cols,hk],by simp [kn],df⟩
    push Not at a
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
      · rw [erase_eq_of_notMem b] at eq
        exact Or.inr (by rw [←eq,card_erase_add_one a])
      · rw [erase_eq_of_notMem a] at eq
        exact Or.inl (by rw [eq,card_erase_add_one b])
      simp [a,b] at di
    refine ⟨none,by simp [cols],by simp,?_⟩
    simp [bit];omega
  exact ⟨some i,by simp [cols,hi],n,di⟩
