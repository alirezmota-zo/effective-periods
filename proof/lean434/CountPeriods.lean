import PeriodFactor.Countable

/-! Countability in the integral presentation. The proofs in
`PeriodFactor.Countable` use finite Boolean depth of rational semialgebraic
formulas, followed by the polynomial presentation of an algebraic adjunction. -/

namespace NumericalBridge
open PeriodFactor.Numbers

theorem count_k : Countable k := countable_k

theorem count_periods : Countable P := countable_P

end NumericalBridge

#print axioms NumericalBridge.count_k
#print axioms NumericalBridge.count_periods
