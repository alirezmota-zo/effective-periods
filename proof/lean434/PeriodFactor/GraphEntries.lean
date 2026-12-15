import PeriodFactor.MatrixOrbit
import PeriodFactor.GraphTuple

/-! # Polynomial entries and restricted actions on a comparison matrix -/

noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial

variable {k K ι κ : Type*} [Field k] [Field K] [Algebra k K] [Fintype ι]

def compression (L : Matrix κ ι k) (R : Matrix ι κ k) :
    κ × κ → MvPolynomial (ι × ι) k :=
  fun ij => ∑ b : ι, (∑ a : ι, C (L ij.1 a) * X (a,b)) * C (R b ij.2)

theorem obs_compression (L : Matrix κ ι k) (R : Matrix ι κ k) (B : Matrix ι ι K) :
    obs (compression L R) B = L.map (algebraMap k K) * B * R.map (algebraMap k K) := by
  apply Matrix.ext
  intro i j
  simp only [obs,Matrix.of_apply,compression,map_sum,map_mul,aeval_C,aeval_X,flat,
    Matrix.mul_apply,Matrix.map_apply]

/-- Restrict the intertwining identity to the columns fixed by S.
Once hL is known the separate stability identity hS is redundant. -/
theorem compress_stable [Fintype κ] (D : Matrix ι κ K) (L' : Matrix κ ι K)
    (U : Matrix ι ι K) (A : Matrix κ κ K) (S : Matrix ι ι K)
    (hD : S * D = D) (hS : S * U * S = U * S) (hL : L' * U * S = A * L' * S) :
    L' * U * D = A * (L' * D) := by
  have stable : S * (U * D) = U * D := by
    simpa only [Matrix.mul_assoc,hD] using congrArg (fun M : Matrix ι ι K => M * D) hS
  have e := congrArg (fun M : Matrix κ ι K => M * D) hL
  rw [Matrix.mul_assoc,← stable]
  simpa only [stable,Matrix.mul_assoc,hD] using e

end PeriodFactor.FiniteMotion
