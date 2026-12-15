module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Defs
public import PeriodFactor.SignElimination

@[expose] public section


/-! # Identify the upstream period ring with the actual rational integral algebra -/
namespace NumericalBridge
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence (qbar)

namespace Up
abbrev presentation := OAI.NumberTheory.Transcendence.KZ.Presentation
abbrev realPeriod := OAI.NumberTheory.Transcendence.KZ.IsRealPeriod
end Up

theorem exact_real (r : ℝ) : Up.realPeriod r ↔ KZ.IsRealPeriod r := by
  constructor
  · rintro ⟨n,p,h,e⟩
    exact ⟨n,⟨p.region,p.numerator,p.denominator⟩,h,e⟩
  · rintro ⟨n,p,h,e⟩
    exact ⟨n,⟨p.region,p.numerator,p.denominator⟩,h,e⟩

theorem exact_ring : OAI.NumberTheory.Transcendence.KZ.periodRing = P := by
  have e : {r : ℝ | Up.realPeriod r} = {r : ℝ | KZ.IsRealPeriod r} :=
    Set.ext exact_real
  exact (congrArg (fun s : Set ℝ => Algebra.adjoin qbar (Complex.ofReal '' s)) e).trans kz_eq

theorem exact_membership (z : ℂ) :
    z ∈ OAI.NumberTheory.Transcendence.KZ.periodRing ↔ z ∈ P := by
  rw [exact_ring]
end NumericalBridge

#check NumericalBridge.exact_real
#print axioms NumericalBridge.exact_real
#check NumericalBridge.exact_ring
#print axioms NumericalBridge.exact_ring
#check NumericalBridge.exact_membership
#print axioms NumericalBridge.exact_membership
