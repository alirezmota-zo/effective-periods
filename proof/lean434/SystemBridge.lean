import OAI.NumberTheory.Transcendence.Groups.RSys.Defs
import ActualRing

/-! # The upstream right genericity predicate and real involution -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion Matrix ComplexConjugate
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
variable {I : Type*} {ι : Type} [DecidableEq ι] [Fintype ι] (X : RSys qbar I ι)

theorem system_iff : X.Generic ↔ KGeneric X.P X.group := comparison_iff X.P X.group

theorem system_orbit (h : X.Generic) : MatrixOrbit k (X.P⁻¹).val X.group :=
  ((system_iff X).mp h).orbit

theorem system_bar (g : X.group) :
    ∃ g' : X.group, taut X.group g' = (taut X.group g).map conj := by
  let σ : GalC := Complex.conjAe.toRingEquiv
  have hs : Fixes σ ℚ := by
    intro r
    simp
  exact ⟨⟨twist σ g.val, X.definedOver_group σ hs g.property⟩,rfl⟩

def logBlock : Matrix (Fin 2) (Fin 2) ℂ := !![(tau:ℂ),0;(logTwo:ℂ),1]

theorem log_unit : IsUnit logBlock := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  change IsUnit ((tau:ℂ) * 1 - 0 * (logTwo:ℂ))
  rw [mul_one,zero_mul,sub_zero]
  exact isUnit_iff_ne_zero.mpr tau_cne

theorem log_entries (i j : Fin 2) : logBlock i j ∈ P := by
  fin_cases i <;> fin_cases j
  · exact tau.property
  · exact P.zero_mem
  · exact logTwo.property
  · exact P.one_mem

theorem log_pair (h : X.Generic) (eff : ∀ l, flat (X.P⁻¹).val l ∈ P)
    (F : Piece (X.P⁻¹).val X.group logBlock) :
    ∃ T : PairBlock tau logTwo, T.RealGroup ∧
      Algebra.adjoin k (Set.range (flat (X.P⁻¹).val)) ≤
      Algebra.adjoin k (Set.range (flat T.B)) := by
  let W := fromBlocks (X.P⁻¹).val 0 0 logBlock
  have hw : ∀ l, flat W l ∈ P := by
    rintro ⟨i|i,j|j⟩
    · exact eff (i,j)
    · exact P.zero_mem
    · exact P.zero_mem
    · exact log_entries i j
  have hr : TwoRows W (.inr 0) (.inr 1) := by
    constructor <;> rintro (l|l)
    all_goals first | (simp [W]; done) | (fin_cases l <;> rfl)
  let T : PairBlock tau logTwo := {
    ix := ι ⊕ Fin 2
    B := W
    G := (F.full log_unit).range
    O := F.orbit log_unit (system_orbit X h)
    i := .inr 0
    j := .inr 1
    ne := by simp
    rows := hr
    scale := rfl
    value := rfl
    effective := hw }
  refine ⟨T,?_,Algebra.adjoin_mono ?_⟩
  · rintro g ⟨u,hu⟩
    subst g
    obtain ⟨v,hv⟩ := system_bar X u
    exact ⟨F.full log_unit v,⟨v,rfl⟩,F.full_bar log_unit u v hv⟩
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨(Sum.inl i,Sum.inl j),rfl⟩

theorem scale_block (h : X.Generic) (eff : ∀ l, flat (X.P⁻¹).val l ∈ P)
    (F : Piece (X.P⁻¹).val X.group blockEight) (i : I)
    (hit : overC F.L * ((X.T i).val * F.D) =
      blockEight * diagonal ![(2:ℂ)^8,2^5,1]) : Nonempty EightBlock := by
  let p : X.group := ⟨X.T i,X.T_mem_group i⟩
  obtain ⟨q,hq⟩ := system_bar X p
  obtain ⟨T,_⟩ := Piece.direct (F := F) (system_orbit X h) eff p q hq hit
  exact ⟨T⟩
end NumericalBridge
