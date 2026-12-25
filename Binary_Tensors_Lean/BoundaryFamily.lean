import Separation
open Binary Finset Aff Plane
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
namespace Family
variable {m : ℕ}
def U (m : ℕ) : Words m := univ
def Rb (m : ℕ) := Sharp.words (U m)
theorem nn (hm : 2 ≤ m) : U m ≠ ∅ := by
  have e : (U m).card = m := by simp [U]
  intro h;rw [h,card_empty] at e;omega
def special (x : Words m) (i : Modes m) : Words m :=
  if i=none ∧ x=∅ then ∅ else U m
def digit (x : Words m) (i : Modes m) :=
  flipB (if i=none then (if x=∅ then false else Sharp.bit (U m) none) else true) (Sharp.bit x i)
def boundaryCode (m : ℕ) : Code (Words m) (Modes m) := (Rb m,special,digit)
theorem legal (hm : 2 ≤ m) : (tab (boundaryCode m)).Two (Rb m) (Dm m) := by
  have h := (Sharp.sharp (U m) (by simpa [U] using hm)).1
  intro x hx y hy ne j
  obtain ⟨i,hi,nji,lab,b⟩ := h x hx y hy ne j
  refine ⟨i,hi,nji,?_⟩
  change (i,special x i) = (i,special y i) ∧ digit x i ≠ digit y i
  have e : (i=none ∧ x=∅) ↔ (i=none ∧ y=∅) := by by_cases g : i=none <;> simp [Sharp.t,Sharp.label,g] at lab ⊢; assumption
  constructor
  · simp only [special,e]
  have f : ∀ s, flipB s (Sharp.bit x i) ≠ flipB s (Sharp.bit y i) := by
    change Sharp.bit x i ≠ Sharp.bit y i at b;intro s;cases s <;> simp [flipB,b]
  by_cases g : i=none
  · have a : x=∅ ↔ y=∅ := by simpa [g] using e
    simp only [digit,if_pos g,a];apply f
  simp only [digit,if_neg g];apply f
theorem zeroMem (m : ℕ) : ∅ ∈ Rb m := by simp [Rb,Sharp.words]
theorem allMem (hm : 2 ≤ m) : U m ∈ Rb m := by
  apply mem_sdiff.mpr
  refine ⟨mem_powerset.mpr (Subset.refl _),?_⟩
  intro h
  obtain ⟨i,_,e⟩ := mem_image.mp h
  have q := congrArg Finset.card e
  simp [U] at q;omega
theorem totalB (m : ℕ) : (Rb m).card + m = 2^m := by simpa [U,Rb] using Sharp.wordSize (U m)
def bidx (hm : 2 ≤ m) : Index (Words m) (Dm m) (2^m) :=
  ⟨boundaryCode m,⟨_,zeroMem m⟩,Nat.le.intro (totalB m),legal hm⟩
def lastD (m : ℕ) : ↥(Dm m) := ⟨none,noneMem m⟩
theorem many (hm : 2 ≤ m) (i : ↥(Dm m)) : ∃ k, k ≠ i ∧ k ≠ lastD m := by
  by_contra e
  have h : (univ : Finset ↥(Dm m)) ⊆ {i,lastD m} := by
    intro k _
    simp only [mem_insert,mem_singleton]
    by_contra a
    push_neg at a
    exact e ⟨k,a⟩
  have a := (card_le_card h).trans (card_le_two)
  rw [card_univ,Fintype.card_coe,dimColumns] at a;omega
theorem inside (hm : 2 ≤ m) : Outside.T (lastD m) ∈ piece (bidx hm) := by
  let t := tab (boundaryCode m)
  let x : ↥(Rb m) := ⟨∅,zeroMem m⟩
  let y : ↥(Rb m) := ⟨U m,allMem hm⟩
  let p : E (↥(Rb m) ⊕ ↥(t.M (Rb m) (Dm m))) := Sum.elim
    (fun r => (if y=r then 1 else 0) + (if x=r then 1 else 0))
    (fun a => if a.val.2=∅ then 1 else 0)
  change Outside.T _ ∈ t.locus _ _ (legal hm)
  rw [Tab.locus,Jac.Frames.full]
  apply sub
  refine ⟨p,?_⟩
  rw [(Outside.twoTerms (lastD m) (many hm)).1]
  funext z
  simp only [run,Jac.Frames.chart,map_sum,map_mul,map_add,map_prod,MvPolynomial.eval_C,
    MvPolynomial.eval_X,p,Sum.elim_inl,Sum.elim_inr,add_mul,ite_mul,one_mul,zero_mul,
    sum_add_distrib,sum_ite_eq,mem_univ,if_true,Pi.add_apply,Jac.tensor]
  congr 1
  · apply prod_congr rfl;intro i _
    change Tab.xaxis (digit (U m) i) (z i) + (if special (U m) i=∅ then Tab.vaxis (digit (U m) i) (z i) else 0) = _
    have b : digit (U m) i = false := by
      rcases i with ⟨_|k,hi⟩
      · simp [digit,flipB,nn hm]
      simp [digit,flipB,Sharp.bit,U]
    rw [b];generalize z i = zz;fin_cases zz <;> simp [special,nn hm,axis,Tab.xaxis,Tab.vaxis,Outside.left]
  apply prod_congr rfl;intro i _
  change Tab.xaxis (digit (∅ : Words m) i) (z i) + (if special (∅ : Words m) i=∅ then Tab.vaxis (digit (∅ : Words m) i) (z i) else 0) = _
  have e : i = lastD m ↔ i.val=none := Subtype.ext_iff
  simp only [Outside.right,e]
  by_cases a : i.val = none
  · generalize z i = zz;fin_cases zz <;> simp [digit,special,a,flipB,Sharp.bit,axis,Tab.xaxis,Tab.vaxis]
  rcases i with ⟨_|k,hi⟩
  · exact False.elim (a rfl)
  generalize z ⟨some k,hi⟩ = zz;fin_cases zz <;> simp [digit,special,nn hm,flipB,Sharp.bit,axis,Tab.xaxis,Tab.vaxis]
#print axioms inside
