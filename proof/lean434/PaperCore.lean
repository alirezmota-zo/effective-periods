import PaperPath
import InstalledFree

namespace NumericalBridge
open OAI.NumberTheory.Transcendence
open Groups Curves Upstream

theorem source_of_core_paths {p : RSys.Pred qbar HT} (h : Core p) (paths : PathsIn p) :
    HasFiniteSource :=
  @hasFiniteSource_of_paths freeLine p p h le_rfl paths

theorem paper_of_core_paths {p : RSys.Pred qbar HT} (h : Core p) (paths : PathsIn p) :
    Paper :=
  paper_of_finite_source (source_of_core_paths h paths)

end NumericalBridge
#check @NumericalBridge.source_of_core_paths
#print axioms NumericalBridge.source_of_core_paths
#check @NumericalBridge.paper_of_core_paths
#print axioms NumericalBridge.paper_of_core_paths
