import FinitePaths
import FiniteSource

namespace NumericalBridge
open OAI.NumberTheory.Transcendence
open Groups Curves Upstream

theorem target_of_paths [FreeLine] {p q : RSys.Pred qbar HT}
    (h : Core p) (hq : q ≤ p) (paths : PathsIn q) : PeriodFactor.Numbers.Target :=
  target_of_finite_source (hasFiniteSource_of_paths h hq paths)

end NumericalBridge
#check @NumericalBridge.target_of_paths
#print axioms NumericalBridge.target_of_paths
