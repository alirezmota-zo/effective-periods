import PathProjection
import WordCuts

/-! # Projecting the actual columns of a word-indexed frame

It is enough to compare the Betti column spaces of the source path
and its shuffle frame. No projected matrices or cut identities are
assumed in this statement.
-/
noncomputable section
namespace NumericalBridge.Depth
open Matrix
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000

abbrev Short := {w : Word // w.length ≤ 8}

def chosen : Fin 3 ↪ Short where
  toFun := ![⟨SeriesData.topWord,by decide⟩,⟨tail3,by decide⟩,⟨[],by decide⟩]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction

variable {M n : Type} [Monoid M] [Fintype n] [DecidableEq n]

def frame (D : SeriesData M) (w : n ≃ Short) : Matrix n n ℂ :=
  Matrix.of fun i j =>
    (tau:ℂ)^(w j).val.length * D.c (D.colWord (w j).val) (w i).val

def select (w : n ≃ Short) : Fin 3 ↪ n := chosen.trans w.symm.toEmbedding

theorem read_frame (D : SeriesData M) (w : n ≃ Short) (j : n) :
    readRows (select w) *ᵥ (frame D w).col j = D.project (w j).val := by
  have pick (i : Fin 3) : w (select w i) = chosen i := w.apply_symm_apply _
  funext i
  rw [read_apply, Matrix.col,transpose_apply,frame,Matrix.of_apply,pick]
  have h0 : (chosen 0).val = SeriesData.topWord := rfl
  have h1 : (chosen 1).val = tail3 := rfl
  have h2 : (chosen 2).val = [] := rfl
  fin_cases i <;> simp [factor, SeriesData.project,projection,h0,h1,h2]
  ring

variable {p : RSys.Pred qbar HT}

/-- A geometric comparison with the shuffle frame in degree eight. -/
structure SourcePath (p : RSys.Pred qbar HT) where
  mon : Type
  [mul : Monoid mon]
  D : SeriesData mon
  ix : Type
  [fin : Fintype ix]
  [dec : DecidableEq ix]
  w : ix ≃ Short
  Y : TMatrix ix
  geometric : p Y.toSys
  deg : ∀ j, Y.deg j = ((w j).val.length : ℤ)
  compare : ∀ j, Y.P.val.col j ∈ Submodule.span ℚ (Set.range (frame D w).col)
attribute [instance] SourcePath.mul SourcePath.fin SourcePath.dec

def SourcePath.data (B : SourcePath p) : PathData p where
  ix := B.ix
  Y := B.Y
  geometric := B.geometric
  s := select B.w
  deg := by
    intro i
    have e : B.w (select B.w i) = chosen i := B.w.apply_symm_apply _
    rw [B.deg,e]
    fin_cases i <;> rfl
  word := fun i => (B.w i).val
  B := frame B.D B.w
  compare := B.compare
  A := B.D.coeff
  f := B.D.project
  single := B.D.seed.single
  cuts := B.D.cuts
  read := read_frame _ _

theorem PathData.tri (B : PathData p) (F : FrameFamily p) : p triangle.toSys := by
  apply quotient F B.Y B.geometric (readRows B.s) (read_degree _ _ B.deg) (read_surjective B.s)
  intro j
  obtain ⟨c,h⟩ := (Submodule.mem_span_range_iff_exists_fun ..).mp (B.compare j)
  rw [← h,mulVec_sum]
  apply plane.sum_mem
  intro i _
  rw [mulVec_smul,B.read]
  exact plane.smul_mem _ (span_all B.single B.cuts _)

theorem SourcePath.tri (B : SourcePath p) (F : FrameFamily p) : p triangle.toSys :=
  B.data.tri F
end NumericalBridge.Depth
#check NumericalBridge.Depth.SourcePath.tri
#print axioms NumericalBridge.Depth.SourcePath.tri
