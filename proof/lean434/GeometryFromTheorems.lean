import GeometricCore
import FinitePaths
import OAI.NumberTheory.Transcendence.MixedTate.MT.API

/-! Every premise of this declaration has a corresponding closed assembly
in OpenAI math. This file keeps those derivations out of the small build. -/
noncomputable section
namespace NumericalBridge
open OAI.NumberTheory.Transcendence
open Groups MumfordTate Exponential Curves MixedTate Upstream Segment

def CommonGeometry : Prop := ∃ p : RSys.Pred qbar HT, Core p ∧ Lines p

theorem geometry_from_theorems
    [ArchTheorem] [KZ.CellCapture] [Geo.LogComparison]
    [Siegel.RealizeType] [Siegel.CMArithmetic] [Theta.Algebraize]
    [RealizationTheory] [MotiveMatch] [ArchTheory] [KZ.CellReverse]
    [FreeLine] (mtGeo : MTGeo) (mtPaths : MTPaths) : CommonGeometry := by
  exact ⟨HGeometric, geometricCore,
    lines_of_paths (p := HGeometric) (q := IsMixedTate) mtGeo mtPaths⟩

end NumericalBridge
#check @NumericalBridge.geometry_from_theorems
#print axioms NumericalBridge.geometry_from_theorems
