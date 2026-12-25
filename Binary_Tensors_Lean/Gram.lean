import Jacobian
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.FinCases
open Finset Jac
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
namespace Gram
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev B := Fin 2
abbrev W (I : Type) := I → B
abbrev Frame (I : Type) := I → B → B → ℝ
def orth (F : Frame I) := ∀ i a b, (∑ c, F i a c * F i b c) = if a=b then 1 else 0
def simple (F : Frame I) (w z : W I) := ∏ i, F i (w i) (z i)
def rot (F : Frame I) (c : V I) : V I := fun z => ∑ w, c w * simple F w z
def signB (a : B) : ℝ := if a=0 then 1 else -1
def parity (w : W I) := ∏ i, signB (w i)
def mono (c : V I) := ∃ s : ℝ, ∀ w, c w ≠ 0 → parity w = s
def aligned (T : V I) := ∃ F c, orth F ∧ mono c ∧ rot F c = T
def closure (T : V I) := ∀ p : MvPolynomial (W I) ℝ,
  (∀ S, aligned S → MvPolynomial.eval S p = 0) → MvPolynomial.eval T p = 0

-- The unscaled mode Gram entry, evaluated over any commutative ring.
def A {K : Type} [CommRing K] (T : W I → K) (j : I) (a b : B) :=
  ∑ z : W I, if z j=a then T z * T (Function.update z j b) else 0
-- Twice the centered Gram matrix.
def D {K : Type} [CommRing K] (T : W I → K) (j : I) (a b : B) :=
  2*A T j a b - if a=b then A T j 0 0 + A T j 1 1 else 0
def applyK {K : Type} [CommRing K] (T : W I → K) : W I → K :=
  fun z => ∑ w, (∏ j, D T j (z j) (w j)) * T w
def minors (T : V I) := ∀ u v, T u * applyK T v - T v * applyK T u = 0
def eigen (T : V I) (F : Frame I) (δ : I → ℝ) := ∀ j a k,
  (∑ b, D T j a b * F j k b) = (δ j * signB k) * F j k a

theorem oneParity {u v : W I} {j : I} (p : parity u = parity v)
    (eq : ∀ k, k ≠ j → u k = v k) : u=v := by
  have same : ∏ k ∈ univ.erase j, signB (u k) = ∏ k ∈ univ.erase j, signB (v k) :=
    prod_congr rfl fun k hk => by rw [eq k (mem_erase.mp hk).1]
  have nz : (∏ k ∈ univ.erase j, signB (v k)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro k _; unfold signB; split <;> simp
  unfold parity at p
  rw [←mul_prod_erase _ _ (mem_univ j), ←mul_prod_erase univ (fun i => signB (v i)) (mem_univ j),same] at p
  have q := mul_right_cancel₀ nz p
  funext i
  by_cases e : i=j
  · subst i
    generalize u j = a at q ⊢
    generalize v j = b at q ⊢
    fin_cases a <;> fin_cases b <;> norm_num [signB] at q ⊢
  exact eq _ e

theorem gramPair (F : Frame I) (hf : orth F) (u v : W I) (j : I) (a b : B) :
    (∑ z : W I, if z j=a then simple F u z * simple F v (Function.update z j b) else 0) =
    ∏ k, (if k=j then F j (u j) a * F j (v j) b else if u k=v k then 1 else 0) := by
  let f (k : I) (p : B) := if k=j then
     (if p=a then F j (u j) a * F j (v j) b else 0) else F k (u k) p * F k (v k) p
  have single : ∀ k, ∑ p, f k p =
      if k=j then F j (u j) a * F j (v j) b else if u k=v k then 1 else 0 := by
    intro k; by_cases e : k=j
    · simp [f,e]
    simp [f,e,hf k (u k) (v k)]
  simp_rw [←single]
  rw [Fintype.prod_sum]
  apply sum_congr rfl; intro z _
  by_cases e : z j=a
  · rw [if_pos e]
    unfold simple
    rw [←prod_mul_distrib]
    apply prod_congr rfl; intro k _
    by_cases h : k=j
    · subst k; simp [f,e]
    simp [f,h,Function.update_of_ne h]
  rw [if_neg e]; symm
  apply prod_eq_zero (mem_univ j); simp [f,e]

theorem gramRotAt (F : Frame I) (hf : orth F) (c : V I) (j : I)
    (sep : ∀ u v, c u ≠ 0 → c v ≠ 0 → (∀ k, k ≠ j → u k = v k) → u = v) (a b : B) :
    A (rot F c) j a b = ∑ u, c u ^ 2 * (F j (u j) a * F j (u j) b) := by
  unfold A rot
  have aux : ∀ z : W I,
      (if z j=a then (∑ w, c w * simple F w z) *
        (∑ w, c w * simple F w (Function.update z j b)) else 0) =
      ∑ u, ∑ v, c u*c v*(if z j=a then simple F u z * simple F v (Function.update z j b) else 0) := by
    intro z; split
    · rename_i e; rw [sum_mul_sum]; apply sum_congr rfl;intro u _
      apply sum_congr rfl;intro v _;ring
    · rename_i e;simp [e]
  simp_rw [aux]
  rw [sum_comm]
  apply sum_congr rfl; intro u _
  rw [sum_comm]
  simp_rw [←mul_sum,gramPair F hf]
  rw [Fintype.sum_eq_single u]
  · simp [sq]
  intro v ne
  by_cases cu : c u=0
  · simp [cu]
  by_cases cv : c v=0
  · simp [cv]
  have diff : ∃ k, k ≠ j ∧ u k ≠ v k := by
    apply Classical.byContradiction; intro fail
    push_neg at fail
    exact ne (sep u v cu cv fail).symm
  obtain ⟨k,n,df⟩ := diff
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_univ k);simp [n,df]

theorem gramRot (F : Frame I) (hf : orth F) (c : V I) (mc : mono c) (j : I) (a b : B) :
    A (rot F c) j a b = ∑ u, c u ^ 2 * (F j (u j) a * F j (u j) b) := by
  obtain ⟨s,hs⟩ := mc
  exact gramRotAt F hf c j (fun u v hu hv => oneParity ((hs u hu).trans (hs v hv).symm)) a b

def gap (c : V I) (j : I) : ℝ :=
  (∑ u, c u ^ 2 * (if u j=0 then (1:ℝ) else 0)) -
  (∑ u, c u ^ 2 * (if u j=1 then (1:ℝ) else 0))

theorem eigenRotAt (F : Frame I) (hf : orth F) (c : V I) (j : I)
    (sep : ∀ u v, c u ≠ 0 → c v ≠ 0 → (∀ k, k ≠ j → u k = v k) → u = v) (a k : B) :
    (∑ b, D (rot F c) j a b * F j k b) = (gap c j * signB k) * F j k a := by
  let l := fun j k => ∑ u, c u ^ 2 * (if u j=k then (1:ℝ) else 0)
  have ax : ∀ a k, (∑ b, A (rot F c) j a b * F j k b) = l j k * F j k a := by
    intro a k
    simp_rw [gramRotAt F hf c j sep,sum_mul]
    rw [sum_comm]
    unfold l;rw [sum_mul]
    apply sum_congr rfl;intro u _
    rw [←hf j (u j) k,mul_sum,sum_mul]
    by_cases n : u j=k
    · apply sum_congr rfl; intro b _; rw [n];ring
    rw [←sum_mul,←mul_sum,hf,if_neg n,mul_zero,zero_mul]
    have e : c u ^ 2 * F j (u j) a * (∑ b, F j (u j) b * F j k b) = 0 :=
      by rw [hf,if_neg n,mul_zero]
    rw [mul_sum] at e
    refine Eq.trans ?_ e;apply sum_congr rfl;intro b _;ring
  have tr : A (rot F c) j 0 0 + A (rot F c) j 1 1 = l j 0 + l j 1 := by
    unfold l;rw [gramRotAt F hf c j sep,gramRotAt F hf c j sep,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl;intro u _
    rw [←mul_add,←mul_add]
    have e := hf j (u j) (u j)
    rw [Fin.sum_univ_two,if_pos rfl] at e
    rw [e];generalize u j = b;fin_cases b <;> norm_num
  change _ = ((l j 0 - l j 1) * signB k) * F j k a
  simp only [D,sub_mul,ite_mul,zero_mul,sum_sub_distrib,tr,Finset.sum_ite_eq,mem_univ,
    if_true,mul_assoc,←mul_sum,ax]
  fin_cases k <;> norm_num [signB] <;> ring

theorem eigenRot (F : Frame I) (hf : orth F) (c : V I) (mc : mono c) :
    ∃ δ, eigen (rot F c) F δ := by
  obtain ⟨s,hs⟩ := mc
  exact ⟨gap c, fun j => eigenRotAt F hf c j
    (fun u v hu hv => oneParity ((hs u hu).trans (hs v hv).symm))⟩

theorem unique (F : Frame I) (hf : orth F) (c : V I) (u : W I) :
    ∑ z, rot F c z * simple F u z = c u := by
  unfold rot
  simp_rw [sum_mul]
  rw [sum_comm]
  have e : ∀ v, (∑ z, simple F v z * simple F u z) = if v=u then 1 else 0 := by
    intro v
    change (tensor (fun i => F i (v i)) ⬝ᵥ tensor (fun i => F i (u i))) = _
    rw [inner]
    by_cases n : v=u
    · subst v;rw [if_pos rfl]; apply prod_eq_one;intro i _
      exact (hf i (u i) (u i)).trans (if_pos rfl)
    rw [if_neg n]; rw [funext_iff] at n;push_neg at n
    obtain ⟨i,hi⟩ := n
    exact prod_eq_zero (mem_univ i) ((hf i (v i) (u i)).trans (if_neg hi))
  simp_rw [mul_assoc,←mul_sum,e];simp

theorem applyEigen (F : Frame I) (c : V I) (δ : I → ℝ) (ev : eigen (rot F c) F δ) (z : W I) :
    applyK (rot F c) z = rot F (fun w => c w * ((∏ j,δ j)*parity w)) z := by
  unfold applyK
  conv_lhs =>
    arg 2; ext w; rhs; unfold rot
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  have e : (∑ w, (∏ j, D (rot F c) j (z j) (w j)) * simple F u w) =
      ((∏ j,δ j)*parity u)*simple F u z := by
    unfold simple parity
    simp_rw [←prod_mul_distrib]
    rw [←Fintype.prod_sum (κ:=fun _ : I => B) (fun j b => D (rot F c) j (z j) b * F j (u j) b)]
    apply prod_congr rfl;intro i _;exact ev i (z i) (u i)
  rw [mul_assoc,←e,mul_sum]
  apply sum_congr rfl; intro v _;ring


theorem alignedMinor (T : V I) (h : aligned T) : minors T := by
  obtain ⟨F,c,hf,mc,rfl⟩ := h
  obtain ⟨δ,ev⟩ := eigenRot F hf c mc
  obtain ⟨s,hs⟩ := mc
  have e : ∀ z, applyK (rot F c) z = ((∏ j,δ j)*s) * rot F c z := by
    intro z;rw [applyEigen F c δ ev]
    unfold rot; rw [mul_sum];apply sum_congr rfl;intro w _
    by_cases h : c w = 0
    · simp [h]
    simp only [hs w h];ring
  intro u v;rw [e,e];ring

theorem closureMinor (T : V I) (h : closure T) : minors T := by
  intro u v
  let Z : W I → MvPolynomial (W I) ℝ := MvPolynomial.X
  let f := Z u * applyK Z v - Z v * applyK Z u
  have spec : ∀ S : V I, MvPolynomial.eval S f = S u * applyK S v - S v * applyK S u := by
    intro S
    simp only [f,Z,applyK,A,D,map_sub,map_mul,map_sum,map_prod,map_ofNat,map_add,
      apply_ite (MvPolynomial.eval S),map_zero,MvPolynomial.eval_X]
  rw [←spec]
  exact h f (fun S hs => (spec S).trans (alignedMinor S hs u v))

theorem parityOfMinors (F : Frame I) (hf : orth F) (c : V I) (δ : I → ℝ)
    (ev : eigen (rot F c) F δ) (nz : ∀ i, δ i ≠ 0) (m : minors (rot F c)) : mono c := by
    by_cases zero : ∀ u, rot F c u = 0
    · refine ⟨1,?_⟩
      intro w hw
      have e := unique F hf c w
      simp [zero] at e
      exact (hw e.symm).elim
    push_neg at zero
    obtain ⟨u,hu⟩ := zero
    let K := ∏ j,δ j
    have nk : K ≠ 0 := prod_ne_zero_iff.mpr fun j _ => nz j
    refine ⟨applyK (rot F c) u / (rot F c u * K),?_⟩
    intro w hw
    have q : rot F c u * (∑ z, applyK (rot F c) z * simple F w z) =
        (∑ z, rot F c z * simple F w z) * applyK (rot F c) u := by
      rw [mul_sum,sum_mul]; apply sum_congr rfl;intro z _
      rw [←mul_assoc,sub_eq_zero.mp (m u z)];ring
    conv_lhs at q => rhs;arg 2;ext z;lhs;rw [applyEigen F c δ ev]
    rw [unique F hf,unique F hf] at q
    apply (eq_div_iff (mul_ne_zero hu nk)).mpr
    apply mul_left_cancel₀ hw
    change rot F c u * (c w * (K * parity w)) = _ at q
    rw [←q];ring
theorem criterion (F : Frame I) (hf : orth F) (c : V I) (δ : I → ℝ)
    (ev : eigen (rot F c) F δ) (nz : ∀ i, δ i ≠ 0) :
    (closure (rot F c) ↔ minors (rot F c)) ∧ (minors (rot F c) ↔ mono c) := by
  have a : mono c → aligned (rot F c) := fun mc => ⟨F,c,hf,mc,rfl⟩
  have b := parityOfMinors F hf c δ ev nz
  exact ⟨⟨closureMinor _,fun m _ hp => hp _ (a (b m))⟩, b,fun mc => alignedMinor _ (a mc)⟩
#print axioms closureMinor
#print axioms criterion
