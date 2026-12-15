import PaperSignatures
import InstalledFree
import InstalledSiegel

namespace NumericalBridge
open OAI.NumberTheory.Transcendence
open Groups MumfordTate Exponential Curves MixedTate Upstream Segment

theorem source_from_eleven
    [ArchTheorem] [KZ.CellCapture] [Geo.LogComparison]
    [Siegel.CMArithmetic] [Theta.Algebraize]
    [RealizationTheory] [MotiveMatch] [ArchTheory] [KZ.CellReverse]
    (mtGeo : MTGeo) (mtPaths : MTPaths) : HasFiniteSource :=
  @finiteSource_from_theorems _ _ _ realizeType _ _ _ _ _ _ freeLine mtGeo mtPaths

theorem paper_from_eleven
    [ArchTheorem] [KZ.CellCapture] [Geo.LogComparison]
    [Siegel.CMArithmetic] [Theta.Algebraize]
    [RealizationTheory] [MotiveMatch] [ArchTheory] [KZ.CellReverse]
    (mtGeo : MTGeo) (mtPaths : MTPaths) : Paper :=
  paper_of_finite_source (source_from_eleven mtGeo mtPaths)

end NumericalBridge
#check @NumericalBridge.source_from_eleven
#print axioms NumericalBridge.source_from_eleven
#check @NumericalBridge.paper_from_eleven
#print axioms NumericalBridge.paper_from_eleven
