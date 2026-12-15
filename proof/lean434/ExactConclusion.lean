import ExactPresentation
import Goel

namespace NumericalBridge
open OAI.NumberTheory.Transcendence Groups Upstream

/-- Complete list of numerical statements, with the coefficient maps and
the specialization to Goel's Question 7.3 explicit. -/
def Conclusions : Prop := Paper ∧ ExactPresentation.Joint ∧ Question73

theorem conclusions_of_finite_source (h : HasFiniteSource) : Conclusions :=
  let H := ExactPresentation.paper h
  ⟨H.1,H.2,answer_of_paper H.1⟩

theorem conclusions_of_core_paths {p : RSys.Pred qbar HT} (h : Core p) (paths : PathsIn p) :
    Conclusions :=
  conclusions_of_finite_source (source_of_core_paths h paths)

end NumericalBridge
#check @NumericalBridge.conclusions_of_core_paths
#print axioms NumericalBridge.conclusions_of_core_paths
#print axioms NumericalBridge.conclusions_of_finite_source
