import InstalledCMArithmetic
import PaperTen
import PaperEleven
import InstalledFree
import InstalledSiegel

namespace NumericalBridge
open OAI.NumberTheory.Transcendence
open Groups MumfordTate Exponential Curves MixedTate Upstream Segment

theorem source_from_nine
    [ArchTheorem] [KZ.CellCapture] [Geo.LogComparison]
    [RealizationTheory] [MotiveMatch] [ArchTheory] [KZ.CellReverse]
    (mtGeo : MTGeo) (mtPaths : MTPaths) : HasFiniteSource :=
  @finiteSource_from_theorems _ _ _ realizeType Siegel.CMArithmetic.periodProof Theta.Algebraize.periodProof _ _ _ _ freeLine mtGeo mtPaths

theorem paper_from_nine
    [ArchTheorem] [KZ.CellCapture] [Geo.LogComparison]
    [RealizationTheory] [MotiveMatch] [ArchTheory] [KZ.CellReverse]
    (mtGeo : MTGeo) (mtPaths : MTPaths) : Paper :=
  paper_of_finite_source (source_from_nine mtGeo mtPaths)

end NumericalBridge
#check @NumericalBridge.source_from_nine
#print axioms NumericalBridge.source_from_nine
#check @NumericalBridge.paper_from_nine
#print axioms NumericalBridge.paper_from_nine
