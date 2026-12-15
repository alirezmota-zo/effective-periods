import FiniteConclusion
import FiniteSource

namespace NumericalBridge

theorem numerical_target : PeriodFactor.Numbers.Target :=
  target_of_finite_source hasFiniteSource

end NumericalBridge
#check NumericalBridge.numerical_target
#print axioms NumericalBridge.numerical_target
#print PeriodFactor.Numbers.Target
#print PeriodFactor.Numbers.P
#print PeriodFactor.Numbers.generators
#print PeriodFactor.Numbers.TwentyTwo
