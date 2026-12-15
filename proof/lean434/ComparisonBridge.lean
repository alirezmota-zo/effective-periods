import CoordsBridge
import CoordinatesLocus
import PeriodFactor.KPiece

/-! # Exact passage from the right Zariski torsor to the inverse-entry criterion -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion MvPolynomial
open OAI.NumberTheory.Transcendence.Groups
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => (Matrix ι ι ℂ)ˣ

theorem closure_iff (A B : M) : B ∈ zClosureOver k {A} ↔
    ∀ p : MvPolynomial (Bool × ι × ι) k,
      aeval (glEntries A) p = 0 → aeval (glEntries B) p = 0 := by
  rw [zClosureOver,mem_closure,← gl_locus]
  let Y := fun l => fun g : M => glEntries g l
  have hy : coords M = (aeval (R := ℂ) Y).range := by
    rw [coords_eq,Algebra.adjoin_range_eq_range_aeval]
  constructor
  · intro h p hp
    have h0 : aeval Y p ∈ coords M := by rw [hy]; exact ⟨p,rfl⟩
    rw [← pull_eval]
    refine h ⟨_,h0⟩ ?_
    intro g hg
    obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp hg
    obtain ⟨hs,hs'⟩ := Set.mem_iUnion.mp hσ
    rcases hs' with ⟨a,ha,rfl⟩
    obtain rfl : a = A := ha
    exact (pull_eval _ _).trans (hp σ hs)
  · intro h f hf
    obtain ⟨p,hp⟩ := (show f.val ∈ (aeval (R := ℂ) Y).range from (by rw [← hy]; exact f.property))
    have ep (g : M) : f.val g = aeval (glEntries g) p := by
      rw [← hp]; exact pull_eval _ _
    rw [ep]
    apply h
    intro σ hs
    rw [← ep]
    apply hf
    exact Set.mem_iUnion.mpr ⟨σ,Set.mem_iUnion.mpr ⟨hs,⟨A,by simp,rfl⟩⟩⟩

theorem comparison_iff (A : M) (G : Subgroup M) :
    zClosureOver k {A} = {B : M | A⁻¹ * B ∈ G} ↔ KGeneric A G := by
  rw [kGeneric_iff]
  have eq : zClosureOver k {A} = {B : M | ∀ p : MvPolynomial (Bool × ι × ι) k,
      aeval (glEntries A) p = 0 → aeval (glEntries B) p = 0} := Set.ext (closure_iff A)
  rw [eq]

theorem inverse_orbit {A : M} {G : Subgroup M}
    (h : zClosureOver k {A} = {B : M | A⁻¹ * B ∈ G}) :
    MatrixOrbit k (A⁻¹).val G :=
  ((comparison_iff A G).mp h).orbit
end NumericalBridge
#check NumericalBridge.comparison_iff
#print axioms NumericalBridge.comparison_iff
#check NumericalBridge.inverse_orbit
#print axioms NumericalBridge.inverse_orbit
