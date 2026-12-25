import StrictDimension
import HalfSupport

open Aff Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

namespace Family
variable {m : ℕ}

theorem halfNotTop (hm : 2 ≤ m) (j : ↥(Dm m)) : ¬half j ⊆ top m := by
  intro inc
  apply halfOutside hm j univ (mem_univ j)
  intro T hT
  exact topParity hm (inc hT)

theorem halfComponent (hm : 2 ≤ m) (j : ↥(Dm m)) :
    component (unrestricted (Dm m) (2^m)) (half j) := by
  have pos : 0 < 2^m := by positivity
  have dn := halfDimension hm j
  have q : 2^(m-1) ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨zclosed _,dn.1,halfSub hm j q,?_⟩
  intro Y _ pr incY incW
  have union : unrestricted (Dm m) (2^m) =
      top m ∪ unrestricted (Dm m) (2^m-1) := by
    rw [pool hm,pool hm,identification,identification]
    exact unionTop hm (by omega) (by omega)
  rw [union] at incW
  have short := (either (zclosed _) (zclosed _) pr incW).resolve_left
    (fun sub => halfNotTop hm j (incY.trans sub))
  apply equalOfInclusion (zclosed _) pr incY dn.2.2
  intro κ inst g hg
  have h := (main hm).2.1.1 g (freeMono short hg)
  omega

/-- One component for each of the m+1 choices of the free mode.
The claim is a lower bound on their number, not a classification. -/
theorem submaximalComponents (hm : 2 ≤ m) :
    Fintype.card ↥(Dm m) = m+1 ∧ Function.Injective (half (m:=m)) ∧
    ∀ j : ↥(Dm m), component (unrestricted (Dm m) (2^m)) (half j) ∧
      half j ≠ top m ∧ dimEq (half j) (2^m+m) ∧
      half j ⊆ unrestricted (Dm m) (2^(m-1)) := by
  refine ⟨by rw [Fintype.card_coe,dimColumns],?_,fun j =>
    ⟨halfComponent hm j,fun eq => halfNotTop hm j eq.subset,
    (halfDimension hm j).2,halfSub hm j le_rfl⟩⟩
  intro j k eq
  by_contra ne
  apply halfOutside hm j (univ.erase k) (mem_erase.mpr ⟨ne,mem_univ _⟩)
  rw [eq]
  exact halfSupport hm k

#print axioms submaximalComponents
end Family
