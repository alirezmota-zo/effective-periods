import PeriodFactor.WeightCurve
import PeriodFactor.FrameCover

/-!
# A common vertex on the affine closure of a comparison orbit
-/
noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial
variable {k K ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι K} {G : Subgroup (Matrix ι ι K)ˣ}
    {W : Matrix ι ι (Polynomial K)}

theorem MatrixOrbit.path [Infinite K] (O : MatrixOrbit k B G)
    (T : TotalWeight G W) (g : (Matrix ι ι K)ˣ) (hg : g ∈ G)
    (p : MvPolynomial (ι × ι) k) (hp : aeval (flat B) p = 0) :
    aeval (flat (pathMatrix (g : Matrix ι ι K) W B)) p = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_univ.diff (Set.finite_singleton (0 : K))).mono
  intro t ht
  obtain ⟨u,hu,he⟩ := T.moves t ht.2
  change (aeval (flat (pathMatrix (g : Matrix ι ι K) W B)) p).eval t = 0
  rw [eval_path]
  change aeval (flat (matAt (pathMatrix (g : Matrix ι ι K) W B) t)) p = 0
  rw [matAt_path,← he]
  exact O.generic (g*u) (G.mul_mem hg hu) p hp

theorem MatrixOrbit.cone [Infinite K] (O : MatrixOrbit k B G)
    (T : TotalWeight G W) (p : MvPolynomial (ι × ι) k) (d : ℕ)
    (hd : ∀ g ∈ G, (aeval (flat (pathMatrix (g : Matrix ι ι K) W B)) p).natDegree ≤ d) :
    Cone (flat B) (detPoly ι k) p d := by
  refine ⟨?_,flat (matAt W 0 * B),?_⟩
  · rw [eval_det]
    exact (B.isUnit_iff_isUnit_det.mp O.unit).ne_zero
  intro q hq hdet
  have hu : IsUnit (restore q) := by
    rw [Matrix.isUnit_iff_isUnit_det,← eval_det (k := k),isUnit_iff_ne_zero]
    exact hdet
  obtain ⟨g,hg,he⟩ := O.lift (restore q) hq hu
  refine ⟨flat (pathMatrix (g : Matrix ι ι K) W B),O.path T g hg,?_,?_,hd g hg⟩
  · intro i
    change flat (matAt (pathMatrix (g : Matrix ι ι K) W B) 0) i = _
    rw [matAt_path,T.fixed g hg]
  · intro i
    change flat (matAt (pathMatrix (g : Matrix ι ι K) W B) 1) i = _
    rw [matAt_path,T.one,mul_one,he]
    rfl

end PeriodFactor.FiniteMotion
