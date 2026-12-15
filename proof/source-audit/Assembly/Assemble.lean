import GeometryFromTheorems
import OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.ComparisonAndExponentials
import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.PeriodsAndApproximation

/-! Generated from the fully qualified theorem names in five pinned modules.
Run this file separately with the upstream assemblies built. -/
theorem NumericalBridge.geometric_witness : NumericalBridge.CommonGeometry :=
  @NumericalBridge.geometry_from_theorems
    (@OAI.NumberTheory.Transcendence.MumfordTate.ArchTheorem.assembled)
    (@OAI.NumberTheory.Transcendence.KZ.CellCapture.assembled)
    (@OAI.NumberTheory.Transcendence.Geo.LogComparison.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Siegel.RealizeType.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Siegel.CMArithmetic.assembled)
    (@OAI.NumberTheory.Transcendence.Theta.Algebraize.assembled)
    (@OAI.NumberTheory.Transcendence.RealizationTheory.assembled)
    (@OAI.NumberTheory.Transcendence.MotiveMatch.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory.assembled)
    (@OAI.NumberTheory.Transcendence.KZ.CellReverse.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.MTGeo.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.MTPaths.assembled)

#check NumericalBridge.geometric_witness
#print axioms NumericalBridge.geometric_witness
