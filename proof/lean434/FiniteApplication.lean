import SegmentAll
import AssemblyApplication

namespace NumericalBridge
open OAI.NumberTheory.Transcendence
open Groups MumfordTate Exponential Curves MixedTate Upstream Segment

theorem finiteSource_from_theorems
    [ArchTheorem] [KZ.CellCapture] [Geo.LogComparison]
    [Siegel.RealizeType] [Siegel.CMArithmetic] [Theta.Algebraize]
    [RealizationTheory] [MotiveMatch] [ArchTheory] [KZ.CellReverse]
    [FreeLine] (mtGeo : MTGeo) (mtPaths : MTPaths) : HasFiniteSource :=
  hasFiniteSource_of_geometry (geometry_from_theorems mtGeo mtPaths)

end NumericalBridge
#check @NumericalBridge.finiteSource_from_theorems
#print axioms NumericalBridge.finiteSource_from_theorems
