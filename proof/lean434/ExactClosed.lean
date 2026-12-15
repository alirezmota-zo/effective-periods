import PaperClosed
import ExactConclusion

theorem NumericalBridge.conclusions : NumericalBridge.Conclusions :=
  NumericalBridge.conclusions_of_finite_source NumericalBridge.hasFiniteSource

#check NumericalBridge.conclusions
#print axioms NumericalBridge.conclusions

theorem NumericalBridge.answer73 : NumericalBridge.Question73 :=
  NumericalBridge.conclusions.2.2

#print NumericalBridge.Conclusions
#print NumericalBridge.Question73
#check NumericalBridge.answer73
#print axioms NumericalBridge.answer73
