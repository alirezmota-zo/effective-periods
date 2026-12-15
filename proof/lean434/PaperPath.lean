import Presentations
import TargetApplication

namespace NumericalBridge
open OAI.NumberTheory.Transcendence
open Groups Curves Upstream

theorem paper_of_paths [FreeLine] {p q : RSys.Pred qbar HT}
    (h : Core p) (hq : q ≤ p) (paths : PathsIn q) : Paper :=
  paper_of_finite_source (hasFiniteSource_of_paths h hq paths)

end NumericalBridge
#check @NumericalBridge.paper_of_paths
#print axioms NumericalBridge.paper_of_paths
