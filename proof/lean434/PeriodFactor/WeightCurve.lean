import PeriodFactor.ConeBound
import PeriodFactor.MatrixOrbit

/-!
# The polynomial curve given by the total weight operator
-/
noncomputable section
namespace PeriodFactor.FiniteMotion
open Polynomial
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

def pathMatrix (g : Matrix ι ι K) (W : Matrix ι ι K[X]) (B : Matrix ι ι K) :=
  g.map C * W * B.map C

def matAt (W : Matrix ι ι K[X]) (t : K) := W.map (evalRingHom t)

omit [DecidableEq ι] in
theorem matAt_path (g : Matrix ι ι K) (W : Matrix ι ι K[X]) (B : Matrix ι ι K) (t : K) :
    matAt (pathMatrix g W B) t = g * matAt W t * B := by
  have e (M : Matrix ι ι K) : (M.map C).map (evalRingHom t) = M := by
    ext i j
    exact eval_C
  unfold matAt pathMatrix
  rw [Matrix.map_mul,Matrix.map_mul,e,e]

/-- The image of the weight-zero projector is fixed pointwise.
All nonzero values of the polynomial matrix lie in the group. -/
structure TotalWeight (G : Subgroup (Matrix ι ι K)ˣ) (W : Matrix ι ι K[X]) : Prop where
  one : matAt W 1 = 1
  moves : ∀ t : K, t ≠ 0 → ∃ g ∈ G, (g : Matrix ι ι K) = matAt W t
  fixed : ∀ g ∈ G, (g : Matrix ι ι K) * matAt W 0 = matAt W 0

def totalMatrix (L R : Matrix ι ι K) (w : ι → ℕ) : Matrix ι ι K[X] :=
  L.map C * Matrix.diagonal (fun j => X ^ w j) * R.map C

theorem totalMatrix_eval (L R : Matrix ι ι K) (w : ι → ℕ) (t : K) :
    matAt (totalMatrix L R w) t = L * Matrix.diagonal (fun j => t ^ w j) * R := by
  have e (M : Matrix ι ι K) : (M.map C).map (evalRingHom t) = M := by
    ext i j
    exact eval_C
  unfold matAt totalMatrix
  rw [Matrix.map_mul,Matrix.map_mul,e,e]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [h]

theorem totalWeight_of_columns {G : Subgroup (Matrix ι ι K)ˣ} {L R : Matrix ι ι K}
    {w : ι → ℕ} (hinv : L*R = 1)
    (hm : ∀ t : K, t ≠ 0 → ∃ g ∈ G,
      (g : Matrix ι ι K) = L * Matrix.diagonal (fun j => t ^ w j) * R)
    (hf : ∀ g ∈ G, ∀ j, w j = 0 → ∀ i, ((g : Matrix ι ι K) * L) i j = L i j) :
    TotalWeight G (totalMatrix L R w) := by
  constructor
  · rw [totalMatrix_eval]
    simpa using hinv
  · intro t ht
    rw [totalMatrix_eval]
    exact hm t ht
  · intro g hg
    rw [totalMatrix_eval,← Matrix.mul_assoc,← Matrix.mul_assoc]
    congr 1
    ext i j
    rw [Matrix.mul_diagonal,Matrix.mul_diagonal]
    by_cases h : w j = 0
    · rw [hf g hg j h i]
    · rw [zero_pow h,mul_zero,mul_zero]

end PeriodFactor.FiniteMotion
