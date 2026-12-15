import CoreStatements
import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Capture
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchPol
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
import OAI.NumberTheory.Transcendence.Exponential.CM.Realize
import OAI.NumberTheory.Transcendence.MixedTate.AV.RAPI
import OAI.NumberTheory.Transcendence.MixedTate.AV.XMatch

/-! Four fields specialized to the geometric predicate. The parameters are upstream comparison theorems. -/
noncomputable section
namespace NumericalBridge.Upstream
open OAI.NumberTheory.Transcendence
open Groups MumfordTate Exponential
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000

theorem tensor : HGeometric.TensorClosed :=
  (archRule qbar).closed

theorem comparison [ArchTheorem] ⦃ι : Type⦄ [DecidableEq ι] [Fintype ι]
    (X : HSys ι) (hx : HGeometric X) : X.ArchComparison := by
  exact ArchTheorem.comparison (K := qbar) le_rfl hx

/-- Only the rational frames used in capture need the lower filtration bound. -/
theorem capture [KZ.CellCapture] [KZ.CellReverse] [FrameMixed] [Geo.LogComparison] : Capture HGeometric := by
  intro S hs
  apply KZ.CellCapture.le (algebraMap ℚ ℂ)
  intro X n r a b
  exact hs r.hsys ((archRule qbar).geometric_rat r) (r.arch_F_top qbar le_rfl)
    (fun i j => KZ.CellReverse.mem r i j) a b

/-- Carry the marking through the Betti frame and identify the
cohomological comparison with a single cell in degree one. -/
theorem cm [Siegel.RealizeType] [Siegel.CMArithmetic] [Theta.Algebraize]
    [RealizationTheory] [MotiveMatch] [ArchTheory] [KZ.CellReverse] : AllCM HGeometric := by
  intro K _ _ m
  obtain ⟨g, τ, M, b, hp⟩ := m.exists_model
  obtain ⟨f, hf⟩ := M.av.exists_frame_mark M.mark
  obtain ⟨X, hX⟩ := f.exists_model.exists
  obtain ⟨r, rfl⟩ := (MotiveMatch.av M.av X).mp hX.realizes
  refine ⟨Siegel.Idx g, _, _, r.hsys, r.hsys_geometric (fun z => z.property),
    fun i j => KZ.CellReverse.mem r i j, b, M.mark.J, hp, ?_⟩
  intro t
  rw [hX.rotation t, hf]

theorem geometricCore [ArchTheorem] [KZ.CellCapture] [Geo.LogComparison]
    [Siegel.RealizeType] [Siegel.CMArithmetic] [Theta.Algebraize]
    [RealizationTheory] [MotiveMatch] [ArchTheory] [KZ.CellReverse] : Core HGeometric where
  tensor := tensor
  comparison := comparison
  capture := capture
  cm := cm

end NumericalBridge.Upstream
#print axioms NumericalBridge.Upstream.geometricCore
