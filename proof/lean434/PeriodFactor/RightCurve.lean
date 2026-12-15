import PeriodFactor.RightDescent
import PeriodFactor.OrbitCone
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Differentiating an orbit through a comparison matrix

A polynomial family through the identity supplies the translated derivatives.
Over an algebraically closed ground field the lifting clause of MatrixOrbit
also gives coefficient descent, by testing each basis coordinate on the
invertible ground-field points. No extra condition on the ideal of relations
over the extension field is needed.
-/

noncomputable section
namespace PeriodFactor.RightDescent
open MvPolynomial FiniteMotion

variable {k K ι σ : Type*} [Field k] [Field K] [Algebra k K]

/-- Expand a polynomial in finitely many members of a vector space basis of K. -/
private theorem expand {β : Type*} (b : Module.Basis β k K) (f : MvPolynomial σ K) :
    ∃ (s : Finset β) (c : β → MvPolynomial σ k),
      f = ∑ i ∈ s, C (b i) * map (algebraMap k K) (c i) := by
  classical
  let s := f.support.biUnion fun m => (b.repr (f.coeff m)).support
  let c (i : β) : MvPolynomial σ k :=
    AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (b.coord i) (map_zero _) f.coeff)
  refine ⟨s, c, ?_⟩
  ext m
  have hs : (b.repr (f.coeff m)).support ⊆ s := by
    by_cases hm : m ∈ f.support
    · exact fun i hi => Finset.mem_biUnion.mpr ⟨m, hm, hi⟩
    · rw [notMem_support_iff.mp hm, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  rw [coeff_sum]
  refine (b.linearCombination_repr (f.coeff m)).symm.trans ?_
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs (fun i a => a • b i)
    (fun i _ => zero_smul _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  rfl

/-- The ideal obtained by extending the ground-field relations. -/
def relations (k : Type*) [Field k] {E : Type*} [Field E] [Algebra k E] (x : σ → E) :
    Ideal (MvPolynomial σ E) :=
  Ideal.map (map (algebraMap k E)) (RingHom.ker (aeval (R := k) x).toRingHom)

/-- Coefficient descent for any polynomial in the extended ideal. -/
theorem transform_of_ideal (L : K →ₗ[k] K) (x : σ → K) (f : MvPolynomial σ K)
    (hf : f ∈ relations k x) : eval x (transform L f) = 0 := by
  have hmul (p : MvPolynomial σ k) (q : MvPolynomial σ K) :
      transform L (map (algebraMap k K) p * q) =
      map (algebraMap k K) p * transform L q := by
    classical
    ext m
    rw [coeff_transform, coeff_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [coeff_map, coeff_transform, ← Algebra.smul_def, map_smul, Algebra.smul_def]
  have h : ∀ q, eval x (transform L (f * q)) = 0 := by
    refine Submodule.span_induction
      (s := map (algebraMap k K) '' (RingHom.ker (aeval (R := k) x).toRingHom :
        Set (MvPolynomial σ k)))
      (p := fun z _ => ∀ q, eval x (transform L (z * q)) = 0) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨p, hp, rfl⟩ q
      change aeval x p = 0 at hp
      rw [hmul, map_mul, eval_map, ← aeval_def, hp, zero_mul]
    · intro q
      simp
    · intro a b _ _ ha hb q
      rw [add_mul, map_add, map_add, ha, hb, zero_add]
    · intro a b _ hb q
      rw [smul_eq_mul, mul_comm a b, mul_assoc]
      exact hb _
  simpa using h 1

variable [Fintype ι]

/-- The velocity matrix at the identity parameter. -/
def velocity (W : Matrix ι ι (Polynomial K)) : Matrix ι ι K :=
  matAt (W.map Polynomial.derivative) 1

theorem chain (W : Matrix ι ι (Polynomial K)) (p : MvPolynomial (ι × ι) k) :
    (Polynomial.derivative (aeval (flat W) p)).eval 1 =
      directional (matAt W 1) (velocity W) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, directional_C]
    change (Polynomial.derivative (Polynomial.C (algebraMap k K a))).eval 1 = 0
    rw [Polynomial.derivative_C, Polynomial.eval_zero]
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.eval_add, hp, hq, directional_add]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, hp, eval_path,
      directional_mul, directional_X, aeval_X, add_comm]
    rfl

theorem velocity_path (g : Matrix ι ι K) (W : Matrix ι ι (Polynomial K)) (B : Matrix ι ι K) :
    velocity (pathMatrix g W B) = g * velocity W * B := by
  have hv : (pathMatrix g W B).map Polynomial.derivative =
      pathMatrix g (W.map Polynomial.derivative) B := by
    ext i j
    simp only [pathMatrix, Matrix.map_apply, Matrix.mul_apply, Polynomial.derivative_sum,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, mul_zero, zero_add,
      add_zero]
  rw [velocity, hv, matAt_path]
  rfl

variable [DecidableEq ι] {B : Matrix ι ι K} {W : Matrix ι ι (Polynomial K)}

/-- For a family built from weight columns, the infinitesimal action
replaces each power by its exponent. -/
theorem velocity_totalMatrix (U V : Matrix ι ι K) (w : ι → ℕ) :
    velocity (totalMatrix U V w) = U * Matrix.diagonal (fun i => (w i : K)) * V := by
  change velocity (pathMatrix U (Matrix.diagonal (fun i => Polynomial.X ^ w i)) V) = _
  rw [velocity_path]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst j
    simp [velocity, matAt, Polynomial.derivative_X_pow]
  · simp [velocity, matAt, hij]

/-- The translated tangent equation uses only nonzero parameter values. -/
theorem curve_tangent [Infinite K] (G : Set (Matrix ι ι K))
    (h1 : matAt W 1 = 1)
    (hm : ∀ g ∈ G, ∀ t : K, t ≠ 0 → g * matAt W t ∈ G)
    (hG : ∀ g ∈ G, ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 →
      aeval (flat (g * B)) p = 0)
    (p : MvPolynomial (ι × ι) k) (hp : aeval (flat B) p = 0) (g : Matrix ι ι K) (hg : g ∈ G) :
    directional (g * B) (g * velocity W * B) p = 0 := by
  have hz : aeval (flat (pathMatrix g W B)) p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ.diff (Set.finite_singleton (0 : K))).mono
    intro t ht
    change (aeval (flat (pathMatrix g W B)) p).eval t = 0
    rw [eval_path]
    change aeval (flat (matAt (pathMatrix g W B) t)) p = 0
    rw [matAt_path]
    exact hG _ (hm g hg t ht.2) p hp
  have h := chain (pathMatrix g W B) p
  rw [hz, map_zero, Polynomial.eval_zero, velocity_path, matAt_path, h1, mul_one] at h
  exact h.symm

variable {G : Subgroup (Matrix ι ι K)ˣ}

/-- View the subgroup as a set of matrices. -/
def matrices (G : Subgroup (Matrix ι ι K)ˣ) : Set (Matrix ι ι K) :=
  (fun g : (Matrix ι ι K)ˣ => (g : Matrix ι ι K)) '' (G : Set (Matrix ι ι K)ˣ)

/-- Every polynomial vanishing on the translates belongs to the extension
of the ground-field relation ideal. This uses only the lift of invertible points. -/
theorem orbit_ideal [IsAlgClosed k] (O : MatrixOrbit k B G)
    (f : MvPolynomial (ι × ι) K)
    (hf : ∀ g ∈ matrices G, eval (flat (g * B)) f = 0) :
    f ∈ relations k (flat B) := by
  classical
  let b := Module.Free.chooseBasis k K
  obtain ⟨s,c,rfl⟩ := expand b f
  have hd : aeval (flat B) (detPoly ι k) ≠ 0 := by
    rw [FiniteMotion.eval_det]
    exact (B.isUnit_iff_isUnit_det.mp O.unit).ne_zero
  have hc (i) (hi : i ∈ s) : aeval (flat B) (c i) = 0 := by
    apply dense _ hd
    intro q hq hdet
    have hu : IsUnit (restore q) := by
      rw [Matrix.isUnit_iff_isUnit_det, ← FiniteMotion.eval_det (k := k), isUnit_iff_ne_zero]
      exact hdet
    obtain ⟨g,hg,he⟩ := O.lift (restore q) hq hu
    have h := hf g ⟨g,hg,rfl⟩
    rw [he] at h
    have hq' (p : MvPolynomial (ι × ι) k) :
        eval (flat ((restore q).map (algebraMap k K))) (map (algebraMap k K) p) =
          algebraMap k K (aeval q p) := by
      rw [eval_map, ← aeval_def]
      exact aeval_algebraMap_apply K q p
    simp only [map_sum, map_mul, eval_C, hq'] at h
    have ha := congrArg (b.coord i) h
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi] at ha
    · rw [mul_comm, ← Algebra.smul_def, map_smul, Module.Basis.coord_apply, b.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one] at ha
      exact ha
    · intro j _ hj
      rw [mul_comm, ← Algebra.smul_def, map_smul, Module.Basis.coord_apply, b.repr_self,
        Finsupp.single_eq_of_ne (Ne.symm hj), smul_zero]
  refine Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _ ?_
  exact Ideal.mem_map_of_mem _ (show c i ∈ RingHom.ker (aeval (R := k) (flat B)).toRingHom
    from hc i hi)

theorem orbit_transform [IsAlgClosed k] (O : MatrixOrbit k B G) (L : K →ₗ[k] K)
    (f : MvPolynomial (ι × ι) K)
    (hf : ∀ g ∈ matrices G, eval (flat (g * B)) f = 0) :
    eval (flat B) (transform L f) = 0 :=
  transform_of_ideal L _ _ (orbit_ideal O f hf)

/-- Descent from the matrix orbit and a polynomial curve in its group. -/
theorem curve_descend [IsAlgClosed k] [Infinite K] (O : MatrixOrbit k B G)
    (h1 : matAt W 1 = 1)
    (hm : ∀ t : K, t ≠ 0 → ∃ g ∈ G, (g : Matrix ι ι K) = matAt W t)
    (L : K →ₗ[k] K) (p : MvPolynomial (ι × ι) k) (hp : aeval (flat B) p = 0) :
    directional B (B * (B⁻¹ * velocity W * B).map L) p = 0 := by
  apply descend_one O.unit (matrices G) L (orbit_transform O L) p
  refine curve_tangent (matrices G) h1 ?_ ?_ p hp
  · rintro _ ⟨g,hg,rfl⟩ t ht
    obtain ⟨u,hu,he⟩ := hm t ht
    exact ⟨g*u, G.mul_mem hg hu, by rw [← he]; rfl⟩
  · rintro _ ⟨g,hg,rfl⟩
    exact O.generic g hg

theorem weight_descend [IsAlgClosed k] [Infinite K] (O : MatrixOrbit k B G)
    (T : TotalWeight G W) (L : K →ₗ[k] K)
    (p : MvPolynomial (ι × ι) k) (hp : aeval (flat B) p = 0) :
    directional B (B * (B⁻¹ * velocity W * B).map L) p = 0 :=
  curve_descend O T.one T.moves L p hp

end PeriodFactor.RightDescent
