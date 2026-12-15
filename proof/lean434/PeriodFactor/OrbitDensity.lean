import PeriodFactor.Ternary
import PeriodFactor.LeftScale

/-!
# Density for polynomial tests with coefficients in an extension field

A polynomial on ground-field points can be tested one linear functional
at a time. The projection to each basis coordinate is a ground-field
polynomial, so density on a principal open applies to every coordinate.
The application to left multiplication only needs the orbit condition on
invertible ground-field points.
-/

noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial
variable {k K E ι : Type*} [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E]

private theorem projected (ℓ : E →ₗ[k] k) (p : MvPolynomial ι E) :
    ∃ r : MvPolynomial ι k, ∀ q : ι → k,
      aeval q r = ℓ (aeval (fun i => algebraMap k E (q i)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C (ℓ a),by intro q; simp⟩
  | add p r hp hr =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hr
    refine ⟨a + b,fun q => ?_⟩
    rw [map_add,ha,hb,map_add,map_add]
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨a * X i,fun q => ?_⟩
    rw [map_mul,ha,aeval_X,map_mul,aeval_X,mul_comm _ (algebraMap k E (q i)),
      ← Algebra.smul_def, map_smul,smul_eq_mul,mul_comm]

variable [IsAlgClosed k] [Fintype ι]

/-- A principal open containing the original tuple suffices to test
vanishing at every ground-field point, even for polynomials over E. -/
theorem dense_over {b : ι → K} (D : MvPolynomial ι k) (hd : aeval b D ≠ 0)
    (p : MvPolynomial ι E)
    (h : ∀ q : ι → k, Point b q → aeval q D ≠ 0 →
      aeval (fun i => algebraMap k E (q i)) p = 0)
    (q : ι → k) (hq : Point b q) : aeval (fun i => algebraMap k E (q i)) p = 0 := by
  classical
  let e := Module.Free.chooseBasis k E
  apply e.repr.injective
  apply Finsupp.ext
  intro i
  rw [map_zero,Finsupp.zero_apply]
  obtain ⟨r,hr⟩ := projected (e.coord i) p
  have rr : aeval b r = 0 := by
    apply dense D hd
    intro v hv hne
    rw [hr,h v hv hne,map_zero]
  exact (hr q).symm.trans (hq r rr)

variable [DecidableEq ι]

theorem left_dense {B L : Matrix ι ι K} (hb : IsUnit B)
    (hp : ∀ Q : Matrix ι ι k, Point (flat B) (flat Q) → IsUnit Q →
      ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 →
        aeval (flat (L * Q.map (algebraMap k K))) p = 0) :
    ∀ Q : Matrix ι ι k, Point (flat B) (flat Q) →
      ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 →
        aeval (flat (L * Q.map (algebraMap k K))) p = 0 := by
  intro Q hQ p e
  let x : (ι × ι) → MvPolynomial (ι × ι) K :=
    fun ij => ∑ j, C (L ij.1 j) * X (j,ij.2)
  let r := aeval x p
  have ev (R : Matrix ι ι k) :
      aeval (fun ij => algebraMap k K (flat R ij)) r =
        aeval (flat (L * R.map (algebraMap k K))) p := by
    let ψ : MvPolynomial (ι × ι) K →ₐ[k] K :=
      (aeval (R := K) (fun ij => algebraMap k K (flat R ij))).restrictScalars k
    change ψ (aeval x p) = _
    rw [comp_aeval_apply]
    have he : (fun j => ψ (x j)) = flat (L * R.map (algebraMap k K)) := by
      funext ⟨a,b⟩
      simp [ψ,x,flat,Matrix.mul_apply]
    rw [he]
  let D := detPoly ι k
  have hd : aeval (flat B) D ≠ 0 := by
    rw [show D = detPoly ι k from rfl,eval_det]
    exact (B.isUnit_iff_isUnit_det.mp hb).ne_zero
  rw [← ev]
  refine dense_over D hd r ?_ (flat Q) hQ
  intro q hq hdet
  have hu : IsUnit (restore q) := by
    rw [Matrix.isUnit_iff_isUnit_det,← eval_det (k := k),isUnit_iff_ne_zero]
    exact hdet
  exact (ev (restore q)).trans (hp (restore q) hq hu p e)

end PeriodFactor.FiniteMotion
