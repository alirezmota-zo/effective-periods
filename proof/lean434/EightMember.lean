import SystemBridge

/-! # The weight-eight matrix as one member of a class

Genericity is needed for the mixed sum. The operator on the
three-dimensional summand is unrestricted.
-/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
variable {I : Type*} {ι : Type} [DecidableEq ι] [Fintype ι]

theorem eight_member (X : RSys qbar I ι) (Y : RSys qbar I (Fin 3))
    (hY : (Y.P⁻¹).val = blockEight) (h : (X.sum Y).Generic)
    (eff : ∀ l, flat (X.P⁻¹).val l ∈ P) :
    ∃ F : TernaryEight, Algebra.adjoin k (Set.range (flat (X.P⁻¹).val)) ≤
      Algebra.adjoin k (Set.range (flat F.B)) := by
  let B := (X.P⁻¹).val
  have O : MatrixOrbit k (fromBlocks B 0 0 blockEight) (X.sum Y).group := by
    rw [← hY]
    exact system_orbit (X.sum Y) h
  let F : TernaryEight := {
    ix := ι ⊕ Fin 3
    B := fromBlocks B 0 0 blockEight
    unit := O.unit
    effective := eight_effective eff
    ternary := O.ternary
    i := .inr 0
    m := .inr 1
    j := .inr 2
    im := by simp
    ji := by simp
    jm := by simp
    rows := eight_lower B
    first := rfl
    second := rfl
    middle := rfl
    last := rfl
    corner := rfl }
  refine ⟨F,Algebra.adjoin_mono ?_⟩
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact ⟨(Sum.inl i,Sum.inl j),rfl⟩

end NumericalBridge
#check NumericalBridge.eight_member
#print axioms NumericalBridge.eight_member
