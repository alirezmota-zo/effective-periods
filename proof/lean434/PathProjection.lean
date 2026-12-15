import DepthQuotient
import PathPrimes

/-! # Reading the three selected rows of a geometric path -/
noncomputable section
namespace NumericalBridge.Depth
open Matrix
open PeriodFactor.Numbers PeriodFactor.Harmonic
open OAI.NumberTheory.Transcendence (qbar ShiftHomog logSpace)
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman (PiOddIndependent)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000

theorem exact_double : (Hoffman.mzv [3,5] : ℂ) = (zeta35:ℂ) := by
  rw [← Z_35, Z_strictZ (good_adm (by decide))]
  rfl

variable {n : Type} [DecidableEq n] [Fintype n] {p : RSys.Pred qbar HT}

def factor : Fin 3 → ℂ := ![-1/5,-1,1]
def readRows (s : Fin 3 ↪ n) : Matrix (Fin 3) n ℂ :=
  Matrix.of fun i j => if s i = j then factor i else 0

theorem read_apply (s : Fin 3 ↪ n) (v : n → ℂ) (i : Fin 3) :
    (readRows s *ᵥ v) i = factor i * v (s i) := by
  simp [readRows,mulVec,dotProduct,ite_mul]

theorem read_surjective (s : Fin 3 ↪ n) : Function.Surjective (readRows s).mulVec := by
  intro v
  let g (i : Fin 3) := v i / factor i
  refine ⟨Function.extend s g 0,?_⟩
  funext i
  rw [read_apply, s.injective.extend_apply]
  have hi : factor i ≠ 0 := by fin_cases i <;> norm_num [factor]
  exact mul_div_cancel₀ _ hi

theorem read_degree (Y : TMatrix n) (s : Fin 3 ↪ n)
    (deg : ∀ i, Y.deg (s i) = weights i) :
    ShiftHomog weights Y.deg 0 (readRows s) := by
  intro i j h
  exact if_neg (fun e => h (by rw [← e,deg,sub_self]))

/-- The path hypothesis asks for the rational column span and three
coefficient identities on an auxiliary representative of that span. -/
structure PathData (p : RSys.Pred qbar HT) where
  ix : Type
  [dec : DecidableEq ix]
  [fin : Fintype ix]
  Y : TMatrix ix
  geometric : p Y.toSys
  s : Fin 3 ↪ ix
  deg : ∀ i, Y.deg (s i) = weights i
  word : ix → List Bool
  B : Matrix ix ix ℂ
  compare : ∀ i, Y.P.val.col i ∈ Submodule.span ℚ (Set.range B.col)
  A : ℕ → ℕ → ℂ
  f : List Bool → Fin 3 → ℂ
  single : Single A
  cuts : Cuts A f
  read : ∀ i, readRows s *ᵥ B.col i = f (word i)
attribute [instance] PathData.dec PathData.fin

theorem PathData.realize (D : PathData p) (F : FrameFamily p) : Member p reverseEight := by
  apply member F
  apply quotient F D.Y D.geometric (readRows D.s) (read_degree _ _ D.deg) (read_surjective D.s)
  intro j
  obtain ⟨c,h⟩ := (Submodule.mem_span_range_iff_exists_fun ..).mp (D.compare j)
  rw [← h,mulVec_sum]
  apply plane.sum_mem
  intro i _
  rw [mulVec_smul,D.read]
  exact plane.smul_mem _ (span_all D.single D.cuts _)

theorem PathData.prime (D : PathData p) (F : FrameFamily p)
    (H : PiOddIndependent) : Prime zeta35 :=
  F.prime_reverse (D.realize F) H

theorem named (D : Cells HT) (K : ∀ z ∈ logSpace, D.frames.Generate (kummer z))
    (S : PolylogSteps D.frames.Generate) (T : PathData D.frames.Generate)
    (H : PiOddIndependent) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo ∧ Prime zetaFive :=
  ⟨D.family.prime_three_path S,T.prime D.family H,D.family.log_two K,
    D.family.prime_five_path S⟩

end NumericalBridge.Depth
#check NumericalBridge.Depth.exact_double
#check NumericalBridge.Depth.quotient
#print NumericalBridge.Depth.PathData
#check NumericalBridge.Depth.named
#print axioms NumericalBridge.Depth.named
