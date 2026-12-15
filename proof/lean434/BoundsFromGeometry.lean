import BoundedSource
import CoreAdapter
import GeometricCore

/-! Bounded factorization needs no marked CM realizations and no path theorem. -/
namespace NumericalBridge
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence
open Groups MumfordTate Upstream

theorem bounded_from_comparison [ArchTheorem] [KZ.CellCapture] [KZ.CellReverse]
    [FrameMixed] [Geo.LogComparison] : BoundedPeriods :=
  Bounds.Input.bounded (p := HGeometric)
    ⟨Upstream.tensor, Upstream.comparison, capture_iff.mp Upstream.capture⟩

end NumericalBridge
#check @NumericalBridge.bounded_from_comparison
#print axioms NumericalBridge.bounded_from_comparison
