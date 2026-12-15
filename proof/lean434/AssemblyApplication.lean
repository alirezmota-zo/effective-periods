import GeometryFromTheorems

/-! Generated from the result types of thirteen pinned geometric assemblies.
Every premise is explicit in this signature-only application. -/
theorem NumericalBridge.geometry_from_signatures
    (h01 : OAI.NumberTheory.Transcendence.MumfordTate.ArchTheorem)
    (h02 : OAI.NumberTheory.Transcendence.KZ.CellCapture)
    (h03 : OAI.NumberTheory.Transcendence.Geo.LogComparison)
    (h04 : OAI.NumberTheory.Transcendence.Exponential.Siegel.RealizeType)
    (h05 : OAI.NumberTheory.Transcendence.Exponential.Siegel.CMArithmetic)
    (h06 : OAI.NumberTheory.Transcendence.Theta.Algebraize)
    (h07 : OAI.NumberTheory.Transcendence.RealizationTheory)
    (h08 : OAI.NumberTheory.Transcendence.MotiveMatch)
    (h09 : OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory)
    (h10 : OAI.NumberTheory.Transcendence.KZ.CellReverse)
    (h11 : OAI.NumberTheory.Transcendence.Curves.FreeLine)
    (h12 : OAI.NumberTheory.Transcendence.MixedTate.MTGeo)
    (h13 : OAI.NumberTheory.Transcendence.MixedTate.MTPaths) :
    NumericalBridge.CommonGeometry :=
  @NumericalBridge.geometry_from_theorems
    h01 h02 h03 h04 h05 h06 h07 h08 h09 h10 h11 h12 h13

#check @NumericalBridge.geometry_from_signatures
#print axioms NumericalBridge.geometry_from_signatures
