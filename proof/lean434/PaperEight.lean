import InstalledRealization
import PaperNine
import PaperTen
import PaperEleven
import InstalledFree
import InstalledSiegel

namespace NumericalBridge
open OAI.NumberTheory.Transcendence
open Groups MumfordTate Exponential Curves MixedTate Upstream Segment

theorem source_from_eight
    [ArchTheorem] [KZ.CellCapture] [Geo.LogComparison]
    [MotiveMatch] [ArchTheory] [KZ.CellReverse]
    (mtGeo : MTGeo) (mtPaths : MTPaths) : HasFiniteSource :=
  @finiteSource_from_theorems _ _ _ realizeType Siegel.CMArithmetic.periodProof Theta.Algebraize.periodProof RealizationTheory.periodProof _ _ _ freeLine mtGeo mtPaths

theorem paper_from_eight
    [ArchTheorem] [KZ.CellCapture] [Geo.LogComparison]
    [MotiveMatch] [ArchTheory] [KZ.CellReverse]
    (mtGeo : MTGeo) (mtPaths : MTPaths) : Paper :=
  paper_of_finite_source (source_from_eight mtGeo mtPaths)

end NumericalBridge
#check @NumericalBridge.source_from_eight
#print axioms NumericalBridge.source_from_eight
#check @NumericalBridge.paper_from_eight
#print axioms NumericalBridge.paper_from_eight
