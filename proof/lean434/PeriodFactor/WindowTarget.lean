import PeriodFactor.OneEntry
import PeriodFactor.OrbitCurve
import PeriodFactor.GradedTest

/-!
# Two matrix criteria for the unchanged numerical statement

The first uses a common finite-table construction for the CM weights
and the Tate curve. The second uses one family of polynomial Hodge paths
for both these tasks and for the mixed translations.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Moving
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

theorem target_of_windows {I H : Type*} [Group I] [Group H]
    (T : OrbitTables I H) (M : T.MatrixAction) (tw : M.Twists) (eff : T.Effective)
    (D : T.Density) (R : T.orbit.PolarizedReadings) (C : T.orbit.Rotations)
    (A : Window.Atlas) (G : GeneratingFrame)
    {Λ : Type} [LinearOrder Λ] [WellFoundedLT Λ] (U : Window.Ordered A G.y Λ) : Target := by
  obtain ⟨Ω,_,⟨V⟩⟩ := M.curve tw eff
  exact target_of_entries (T.weights M D R C) V G U.layers

theorem target_of_probes {I : Type} (D : HodgeData I) (G : GeneratingFrame)
    (W : Grading k P) (B : W.Probes D.H G.y tau) : Target :=
  target_of_detection D G B.test

end PeriodFactor.Numbers
