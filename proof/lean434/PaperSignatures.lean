import PaperPath
import FiniteApplication

namespace NumericalBridge
open OAI.NumberTheory.Transcendence
open Groups MumfordTate Exponential Curves MixedTate Upstream Segment

theorem paper_from_theorems
    [ArchTheorem] [KZ.CellCapture] [Geo.LogComparison]
    [Siegel.RealizeType] [Siegel.CMArithmetic] [Theta.Algebraize]
    [RealizationTheory] [MotiveMatch] [ArchTheory] [KZ.CellReverse]
    [FreeLine] (mtGeo : MTGeo) (mtPaths : MTPaths) : Paper :=
  paper_of_finite_source (finiteSource_from_theorems mtGeo mtPaths)

end NumericalBridge
#check @NumericalBridge.paper_from_theorems
#print axioms NumericalBridge.paper_from_theorems
