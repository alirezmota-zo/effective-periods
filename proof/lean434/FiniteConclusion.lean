import SegmentAll
import Assemble

namespace NumericalBridge
open OAI.NumberTheory.Transcendence MumfordTate MixedTate

theorem finiteSource_HGeometric : FiniteSource HGeometric :=
  @finiteSource_of_paths
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    HGeometric IsMixedTate
    (@Upstream.geometricCore
      (@OAI.NumberTheory.Transcendence.MumfordTate.ArchTheorem.assembled)
      (@OAI.NumberTheory.Transcendence.KZ.CellCapture.assembled)
      (@OAI.NumberTheory.Transcendence.Geo.LogComparison.assembled)
      (@OAI.NumberTheory.Transcendence.Exponential.Siegel.RealizeType.assembled)
      (@OAI.NumberTheory.Transcendence.Exponential.Siegel.CMArithmetic.assembled)
      (@OAI.NumberTheory.Transcendence.Theta.Algebraize.assembled)
      (@OAI.NumberTheory.Transcendence.RealizationTheory.assembled)
      (@OAI.NumberTheory.Transcendence.MotiveMatch.assembled)
      (@OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory.assembled)
      (@OAI.NumberTheory.Transcendence.KZ.CellReverse.assembled))
    (@OAI.NumberTheory.Transcendence.MixedTate.MTGeo.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.MTPaths.assembled)

end NumericalBridge
#check NumericalBridge.finiteSource_HGeometric
#print axioms NumericalBridge.finiteSource_HGeometric

namespace NumericalBridge

theorem hasFiniteSource : HasFiniteSource :=
  ⟨_, finiteSource_HGeometric⟩

end NumericalBridge
#check NumericalBridge.hasFiniteSource
#print axioms NumericalBridge.hasFiniteSource
#print NumericalBridge.HasFiniteSource
#print NumericalBridge.FiniteSource
