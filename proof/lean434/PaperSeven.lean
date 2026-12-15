import InstalledLog
import PaperEight
import Goel
import BoundsFromGeometry

namespace NumericalBridge
open OAI.NumberTheory.Transcendence
open Groups MumfordTate Exponential Curves MixedTate Upstream Segment

theorem source_from_seven
    [ArchTheorem] [KZ.CellCapture]
    [MotiveMatch] [ArchTheory] [KZ.CellReverse]
    (mtGeo : MTGeo) (mtPaths : MTPaths) : HasFiniteSource :=
  @finiteSource_from_theorems _ _ Geo.LogComparison.periodProof realizeType Siegel.CMArithmetic.periodProof Theta.Algebraize.periodProof RealizationTheory.periodProof _ _ _ freeLine mtGeo mtPaths

theorem paper_from_seven
    [ArchTheorem] [KZ.CellCapture]
    [MotiveMatch] [ArchTheory] [KZ.CellReverse]
    (mtGeo : MTGeo) (mtPaths : MTPaths) : Paper :=
  paper_of_finite_source (source_from_seven mtGeo mtPaths)

theorem question73_from_seven
    [ArchTheorem] [KZ.CellCapture] [MotiveMatch] [ArchTheory] [KZ.CellReverse]
    (mtGeo : MTGeo) (mtPaths : MTPaths) : Question73 :=
  answer_of_paper (paper_from_seven mtGeo mtPaths)

theorem bounded_from_four [ArchTheorem] [KZ.CellCapture] [KZ.CellReverse]
    [FrameMixed] : PeriodFactor.Numbers.BoundedPeriods :=
  @bounded_from_comparison _ _ _ _ Geo.LogComparison.periodProof

theorem atomic_from_four [ArchTheorem] [KZ.CellCapture] [KZ.CellReverse]
    [FrameMixed] : AtomicPeriods :=
  atomic_of_bounded bounded_from_four

end NumericalBridge
#check @NumericalBridge.source_from_seven
#print axioms NumericalBridge.source_from_seven
#check @NumericalBridge.paper_from_seven
#print axioms NumericalBridge.paper_from_seven
#check @NumericalBridge.question73_from_seven
#print axioms NumericalBridge.question73_from_seven
#check @NumericalBridge.bounded_from_four
#print axioms NumericalBridge.bounded_from_four
#check @NumericalBridge.atomic_from_four
#print axioms NumericalBridge.atomic_from_four
