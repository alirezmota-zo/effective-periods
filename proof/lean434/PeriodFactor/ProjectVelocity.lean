import PeriodFactor.RightCurve

/-!
# Two independent projections of an infinitesimal matrix

Differentiate the left curve at each translate, then project its coefficients
to obtain a tangent vector at the original matrix. The extended relation
ideal transports this tangent vector to every translate. The right action
now permits a second, independent coefficient projection after conjugation.
-/

noncomputable section
namespace PeriodFactor.RightDescent
open MvPolynomial FiniteMotion

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype ι]

/-- The polynomial Y ↦ dp(Y)[Z Y]. -/
def left (Z : Matrix ι ι K) (p : MvPolynomial (ι × ι) k) : MvPolynomial (ι × ι) K :=
  ∑ ij : ι × ι, ∑ t, C (Z ij.1 t) * map (algebraMap k K) (pderiv ij p * X (t, ij.2))

theorem transform_left (π : K →ₗ[k] K) (Z : Matrix ι ι K) (p : MvPolynomial (ι × ι) k) :
    transform π (left Z p) = left (Z.map π) p := by
  simp only [left, map_sum, transform_term, Matrix.map_apply]

theorem eval_left (B Z : Matrix ι ι K) (p : MvPolynomial (ι × ι) k) :
    eval (flat B) (left Z p) = directional B (Z * B) p := by
  simp only [left, map_sum, map_mul, eval_C, map_X, eval_X, eval_map, directional, aeval_def,
    flat, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl fun t _ =>
    mul_left_comm _ _ _

theorem directional_map (B D : Matrix ι ι K) (p : MvPolynomial (ι × ι) k) :
    directional B D (map (algebraMap k K) p) = directional B D p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [map_C, directional_C, directional_C]
  | add p q hp hq => rw [map_add, directional_add, directional_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_X, directional_mul, directional_mul, hp, directional_X, directional_X,
      aeval_X, aeval_X, aeval_eq_eval, eval_map, ← aeval_def]

/-- The product rule extends tangency to the entire extended ideal. -/
theorem tangent_ideal (B D : Matrix ι ι K)
    (h : ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 → directional B D p = 0)
    (f : MvPolynomial (ι × ι) K) (hf : f ∈ relations k (flat B)) :
    directional B D f = 0 := by
  suffices aeval (flat B) f = 0 ∧ directional B D f = 0 from this.2
  refine Submodule.span_induction
    (s := map (algebraMap k K) '' (RingHom.ker (aeval (R := k) (flat B)).toRingHom :
      Set (MvPolynomial (ι × ι) k)))
    (p := fun z _ => aeval (flat B) z = 0 ∧ directional B D z = 0) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨p,hp,rfl⟩
    change aeval (flat B) p = 0 at hp
    rw [aeval_eq_eval, eval_map, ← aeval_def, directional_map]
    exact ⟨hp, h p hp⟩
  · simp [directional]
  · intro p q _ _ hp hq
    rw [directional_add, map_add, hp.1, hq.1, hp.2, hq.2, zero_add]
    exact ⟨rfl,rfl⟩
  · intro a b _ hb
    rw [smul_eq_mul, map_mul, directional_mul, hb.1, hb.2, mul_zero, mul_zero,
      zero_add]
    exact ⟨rfl,rfl⟩

/-- Pull back a polynomial along Y ↦ g Y. -/
def translate (g : Matrix ι ι K) (p : MvPolynomial (ι × ι) k) : MvPolynomial (ι × ι) K :=
  aeval (fun ij : ι × ι => ∑ j, C (g ij.1 j) * X (j, ij.2)) p

theorem eval_translate (B g : Matrix ι ι K) (p : MvPolynomial (ι × ι) k) :
    aeval (flat B) (translate g p) = aeval (flat (g * B)) p := by
  let ψ : MvPolynomial (ι × ι) K →ₐ[k] K :=
    (aeval (R := K) (flat B)).restrictScalars k
  let x : (ι × ι) → MvPolynomial (ι × ι) K :=
    fun ij => ∑ j, C (g ij.1 j) * X (j, ij.2)
  change ψ (aeval x p) = _
  rw [comp_aeval_apply]
  have he : (fun j => ψ (x j)) = flat (g * B) := by
    funext ⟨a,b⟩
    simp [ψ, x, flat, Matrix.mul_apply]
  rw [he]

theorem directional_translate (B D g : Matrix ι ι K) (p : MvPolynomial (ι × ι) k) :
    directional B D (translate g p) = directional (g * B) (g * D) p := by
  have hx (i : ι × ι) : directional B D (translate g (X i : MvPolynomial (ι × ι) k)) =
      flat (g * D) i := by
    let d : MvPolynomial (ι × ι) K →+ K := {
      toFun := directional B D
      map_zero' := by simp [directional]
      map_add' := directional_add B D }
    change d (translate g (X i : MvPolynomial (ι × ι) k)) = _
    rw [translate, aeval_X, map_sum]
    simp [d, directional_mul, flat, Matrix.mul_apply]
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [translate, aeval_C, directional_C]
    exact directional_C B D (algebraMap k K a)
  | add p q hp hq =>
    rw [show translate g (p + q) = translate g p + translate g q from map_add _ _ _,
      directional_add, directional_add, hp, hq]
  | mul_X p i hp =>
    rw [show translate g (p * X i) = translate g p * translate g (X i : MvPolynomial (ι × ι) k)
      from map_mul _ _ _, directional_mul, directional_mul, eval_translate, eval_translate, hp,
      hx, directional_X]

variable [DecidableEq ι] {B : Matrix ι ι K} {W : Matrix ι ι (Polynomial K)}
    {G : Subgroup (Matrix ι ι K)ˣ}

/-- Translate a tangent vector at B by an arbitrary element of the orbit group. -/
theorem translate_tangent [IsAlgClosed k] (O : MatrixOrbit k B G)
    (D : Matrix ι ι K)
    (h : ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 → directional B D p = 0)
    (p : MvPolynomial (ι × ι) k) (hp : aeval (flat B) p = 0)
    (g : Matrix ι ι K) (hg : g ∈ matrices G) :
    directional (g * B) (g * D) p = 0 := by
  rw [← directional_translate]
  apply tangent_ideal B D h
  apply orbit_ideal O
  obtain ⟨g,hg,rfl⟩ := hg
  rintro _ ⟨u,hu,rfl⟩
  rw [← aeval_eq_eval, eval_translate, ← Matrix.mul_assoc]
  exact O.generic (g * u) (G.mul_mem hg hu) p hp

theorem projected_tangent [IsAlgClosed k] [Infinite K] (O : MatrixOrbit k B G)
    (h1 : matAt W 1 = 1)
    (hm : ∀ t : K, t ≠ 0 → ∃ g ∈ G, (g : Matrix ι ι K) = matAt W t)
    (π : K →ₗ[k] K) (p : MvPolynomial (ι × ι) k) (hp : aeval (flat B) p = 0) :
    directional B ((velocity W).map π * B) p = 0 := by
  rw [← eval_left, ← transform_left]
  apply orbit_transform O
  rintro _ ⟨g,hg,rfl⟩
  rw [eval_left]
  let Y := (g : Matrix ι ι K) * B
  have hz : aeval (flat (pathMatrix 1 W Y)) p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ.diff (Set.finite_singleton (0 : K))).mono
    intro t ht
    obtain ⟨u,hu,he⟩ := hm t ht.2
    change (aeval (flat (pathMatrix 1 W Y)) p).eval t = 0
    rw [eval_path]
    change aeval (flat (matAt (pathMatrix 1 W Y) t)) p = 0
    rw [matAt_path, one_mul, ← he, show Y = (g : Matrix ι ι K) * B from rfl,
      ← Matrix.mul_assoc]
    exact O.generic (u*g) (G.mul_mem hu hg) p hp
  have h := chain (pathMatrix 1 W Y) p
  rw [hz, map_zero, Polynomial.eval_zero, velocity_path, one_mul, matAt_path, h1,
    one_mul, one_mul] at h
  exact h.symm

/-- Project before conjugation and again after conjugation. Neither linear
map needs to preserve multiplication or to be idempotent. -/
theorem projected_curve_descend [IsAlgClosed k] [Infinite K] (O : MatrixOrbit k B G)
    (h1 : matAt W 1 = 1)
    (hm : ∀ t : K, t ≠ 0 → ∃ g ∈ G, (g : Matrix ι ι K) = matAt W t)
    (π L : K →ₗ[k] K) (p : MvPolynomial (ι × ι) k) (hp : aeval (flat B) p = 0) :
    directional B (B * (B⁻¹ * (velocity W).map π * B).map L) p = 0 := by
  apply descend_one O.unit (matrices G) L (orbit_transform O L) p
  intro g hg
  rw [Matrix.mul_assoc g]
  exact translate_tangent O _ (projected_tangent O h1 hm π) p hp g hg

end PeriodFactor.RightDescent
