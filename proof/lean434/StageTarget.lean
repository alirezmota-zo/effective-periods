import StageBlocks

/-! # Observations from embedded matrices. No lifts or endomorphisms as inputs. -/
noncomputable section
namespace NumericalBridge.FrameTower
open PeriodFactor.Numbers PeriodFactor.FiniteMotion ReflectionPoint Frame
open PeriodFactor.Numbers.Galois CMGeometry
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
open NumericalBridge.EulerGap NumericalBridge.OddReflection
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000
variable {T : FrameTower} {d : T.motions.Limit}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℕ} {B : Matrix ι ι ℂ}

def frameOf {I : Type} (X : RSys qbar I ι) (h : X.Generic) : Frame :=
  { ι := ι, ops := I, X := X, gen := h }

structure Installed (d : T.motions.Limit) (w : ι → ℕ) (B : Matrix ι ι ℂ) where
  X : RSys qbar HT ι
  gen : X.Generic
  comparison : (X.P⁻¹).val = B
  loc : T.Place (frameOf X gen)
  doubles : (loc.read d).val = Frame.diag w

namespace Installed
variable (M : Installed d w B)

def eigen : Eigen (M.loc.read d) where
  a := 1
  unit := isUnit_one
  w := w
  eqn := by rw [M.doubles,Matrix.one_mul, inv_one,Matrix.mul_one]; rfl

theorem inc (u : T.motions.Limit) :
    (System.act d).q M.loc M.eigen (inclusion,u) = (M.loc.read u).val :=
  M.eigen.basis_default _ _ rfl

theorem start :
    (System.act d).q M.loc M.eigen T.base = 1 := by
  change (System.act d).q M.loc M.eigen (inclusion,T.identity) = _
  rw [M.inc,M.loc.read_identity,Mot.val_one]

def observe (S : T.System d) : Observed S.blocks T.base w B where
  ops := HT
  X := M.X
  gen := M.gen
  comparison := M.comparison
  q := (System.act d).q M.loc M.eigen
  v i := ((System.act d).q M.loc M.eigen i)⁻¹
  qv i := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    ((System.act d).qu M.loc M.eigen i))
  vq i := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    ((System.act d).qu M.loc M.eigen i))
  qb := M.start
  vb := by erw [M.start,inv_one]
  lift := by
    have h : Lifts (M.X.P⁻¹).val M.X.group ((System.act d).q M.loc M.eigen) := M.loc.lifts _ M.inc
    rw [M.comparison] at h
    exact h
  entries x y := by
    refine ⟨Sum.inl M.loc.n,(M.loc.e x,M.loc.e y),?_,fun i => ?_⟩
    · exact (M.loc.ok.inside x y).trans (congrArg (fun A => A x y) M.comparison)
    let a := System.act d
    let j : S.idx := Sum.inl M.loc.n
    have hz := a.output (T.stage M.loc.n) (S.effective j) (S.main M.loc.n).diagonal.some
      i (M.loc.e x) (M.loc.e y)
    erw [M.loc.ok.entry, a.restrict_place] at hz
    have hm : (frameOf M.X M.gen).B = B := M.comparison
    have hq := a.qr M.loc M.eigen i
    erw [← hq, hm] at hz
    exact hz

end Installed
