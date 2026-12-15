import SystemBridge

/-! # Reading any two-row inverse comparison from a generic direct sum

The operators on both summands are unrestricted. The joint system's
rational structure supplies conjugation and its genericity gives the orbit.
-/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
variable {I : Type*} {ι : Type} [DecidableEq ι] [Fintype ι]

theorem pair_member (X : RSys qbar I ι) (Y : RSys qbar I (Fin 2)) {t y : P}
    (hY : (Y.P⁻¹).val = !![(t:ℂ),0;(y:ℂ),1])
    (h : (X.sum Y).Generic) (eff : ∀ l, flat (X.P⁻¹).val l ∈ P) :
    ∃ T : PairBlock t y, T.RealGroup ∧
      Algebra.adjoin k (Set.range (flat (X.P⁻¹).val)) ≤
      Algebra.adjoin k (Set.range (flat T.B)) := by
  let M := !![(t:ℂ),0;(y:ℂ),1]
  let W := fromBlocks (X.P⁻¹).val 0 0 M
  have O : MatrixOrbit k W (X.sum Y).group := by
    unfold W M
    rw [← hY]
    exact system_orbit (X.sum Y) h
  have hw : ∀ l, flat W l ∈ P := by
    rintro ⟨i|i,j|j⟩
    · exact eff (i,j)
    · exact P.zero_mem
    · exact P.zero_mem
    · fin_cases i <;> fin_cases j
      · exact t.property
      · exact P.zero_mem
      · exact y.property
      · exact P.one_mem
  have hr : TwoRows W (.inr 0) (.inr 1) := by
    constructor <;> rintro (l|l)
    all_goals first | (simp [W]; done) | (fin_cases l <;> rfl)
  let T : PairBlock t y := {
    ix := ι ⊕ Fin 2
    B := W
    G := (X.sum Y).group
    O := O
    i := .inr 0
    j := .inr 1
    ne := by simp
    rows := hr
    scale := rfl
    value := rfl
    effective := hw }
  refine ⟨T,?_,Algebra.adjoin_mono ?_⟩
  · intro g hg
    obtain ⟨g',e⟩ := system_bar (X.sum Y) ⟨g,hg⟩
    exact ⟨g'.val,g'.property,e⟩
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨(Sum.inl i,Sum.inl j),rfl⟩

end NumericalBridge
#check NumericalBridge.pair_member
#print axioms NumericalBridge.pair_member
