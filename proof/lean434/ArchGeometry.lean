import ArchMixed
import CMGeometry
import HodgeSpan
import FrameDiagonal
import FrameAction
import BlockSpectrum

/-! # Geometric tests of a placed archimedean comparison -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion ReflectionPoint Frame
open PeriodFactor.Numbers.Galois
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000
variable {F : Frame} {T : FrameTower}

/-- One operator, its conjugacy class, and the Hodge hypotheses. -/
structure Frame.ArchData (d : F.Mot) where
  X : RSys qbar HT F.ι
  comparison : (X.P⁻¹).val = F.B
  stage : Arch.Stage X
  conjugate : ∃ y ∈ F.X.group, X.T Arch.param = y * (Mot.rep F d).val * y⁻¹


namespace Frame.ArchData
variable {d : F.Mot} (H : Frame.ArchData d)
theorem group : F.X.group = H.X.mt id := by
  rw [← H.stage.group_eq]
  apply le_antisymm
  · exact CMGeometry.orbit_le_group H.X (by rw [H.comparison]; exact F.orbit)
  apply CMGeometry.orbit_le_group F.X
  change MatrixOrbit k F.B H.X.group
  rw [← H.comparison]
  exact system_orbit H.X H.stage.generic

include H in
theorem diagonal : Nonempty (Eigen d) := by
  obtain ⟨M,hM⟩ := H.stage.mhs
  have hc : ∃ y ∈ F.X.group, M.mu HodgeSpan.two = y * (Mot.rep F d).val * y⁻¹ := by
    rw [M.mu_apply,← hM.act]
    exact H.conjugate
  obtain ⟨q,w,hq,eq⟩ := d.diagonalize M (H.stage.piece hM) hc
  exact ⟨⟨q,hq,w,eq⟩⟩
end Frame.ArchData
namespace FrameTower.Action
variable (a : Action T) (l : T.Place F) (he : F.Effective) (H : Frame.ArchData (l.read a.d))

theorem recover (σ : GalC) :
    ∃ y ∈ F.X.group, Arch.action H.X σ =
      y * a.op l (T.dir (Galois.embed ((Arch.restrict σ)⁻¹))) * y⁻¹ := by
  rw [op,a.direction]
  exact (l.point a.p).recover _ H.conjugate σ

def realized := a.block l he H.diagonal.some

theorem covers_span : (a.realized l he H).Spans := by
  apply Block.spans_of_system _ H.X id H.stage.mhs H.group.le
  intro σ
  exact ⟨T.dir (Galois.embed ((Arch.restrict σ)⁻¹)),a.recover l H σ,
    a.samples l he _ _⟩

def geometry : BlockGeometry (a.realized l he H) T.dir T.label where
  spans := a.covers_span l he H
  polar := Arch.block H.X H.stage.weights H.stage.polar H.group.ge
  same i := ⟨_, (Mot.rep F (l.read i.2)).property, a.same l i⟩
  local_dir := a.local_dir l
  recover := a.recover l H

end FrameTower.Action
end NumericalBridge
#print axioms NumericalBridge.FrameTower.Action.geometry
