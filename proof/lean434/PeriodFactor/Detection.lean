import PeriodFactor.Relative
import PeriodFactor.Factors
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Detecting factors of a distinguished irreducible coefficient

Let K be a principal ideal ring and R a domain free as a K-module. On extending
K[Y] to R[Y], both factors in a nontrivial splitting of an irreducible scalar
of K are detected by K[Y]-linear functionals. There is no assumption about
the homogeneity of either factor and the basis can be infinite.
-/

noncomputable section
namespace PeriodFactor.Detection
open MvPolynomial

variable {K R σ A B : Type*} [CommRing K] [CommRing R] [Algebra K R]
  [CommRing A] [CommRing B]

/-- Extend a K-linear functional by applying it separately to every coefficient. -/
def extend (f : R →ₗ[K] K) : MvPolynomial σ R →+ MvPolynomial σ K :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom f.toAddMonoidHom).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

@[simp] theorem coeff_extend (f : R →ₗ[K] K) (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (extend f p).coeff m = f (p.coeff m) := rfl

theorem extend_C (f : R →ₗ[K] K) (a : R) :
    extend f (C a : MvPolynomial σ R) = C (f a) := by
  classical
  ext m
  rw [coeff_extend,coeff_C,coeff_C]
  split <;> simp

theorem extend_mul (f : R →ₗ[K] K) (p : MvPolynomial σ K) (q : MvPolynomial σ R) :
    extend f (map (algebraMap K R) p * q) = p * extend f q := by
  classical
  ext m
  rw [coeff_extend,coeff_mul,coeff_mul,map_sum]
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [coeff_map,coeff_extend,← Algebra.smul_def,map_smul,smul_eq_mul]

/-- Transfer detection through compatible polynomial coordinates. -/
theorem via_coeff (e : A ≃+* MvPolynomial σ R) (b : B ≃+* MvPolynomial σ K)
    (φ : B →+* A) (compat : ∀ r, e (φ r) = map (algebraMap K R) (b r))
    {x : A} {a : R} (hx : e x = C a) (f : R →ₗ[K] K) (hf : f a = 1) :
    Detected φ x := by
  let L : A →+ B := b.symm.toAddEquiv.toAddMonoidHom.comp
    ((extend f).comp e.toAddEquiv.toAddMonoidHom)
  refine ⟨L,?_,?_⟩
  · change b.symm (extend f (e x)) = 1
    rw [hx,extend_C,hf,map_one,map_one]
  · intro r y
    change b.symm (extend f (e (φ r * y))) = r * b.symm (extend f (e y))
    rw [map_mul e,compat,extend_mul,map_mul,b.symm_apply_apply]

section Free
variable [IsDomain R] [Module.Free K R]

/-- A free nonzero algebra reflects divisibility of coefficients. -/
theorem reflect_dvd {a b : K} (hd : algebraMap K R a ∣ algebraMap K R b) : a ∣ b := by
  classical
  let v := Module.Free.chooseBasis K R
  obtain ⟨i⟩ := v.index_nonempty
  obtain ⟨z,hz⟩ := hd
  have h : b • v i = a • (z * v i) := by rw [Algebra.smul_def,hz,mul_assoc,Algebra.smul_def]
  have hh := congrArg (v.coord i) h
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,Module.Basis.coord_apply,v.repr_self,
    Finsupp.single_eq_same,mul_one] at hh
  exact ⟨_,hh⟩

omit [IsDomain R] in
/-- Integral coordinates have a common scalar divisor only if the vector does. -/
theorem coord_divisor {a : K} {x : R} (hd : ∀ f : R →ₗ[K] K, a ∣ f x) :
    algebraMap K R a ∣ x := by
  classical
  let v := Module.Free.chooseBasis K R
  choose g hg using fun i => hd (v.coord i)
  refine ⟨∑ i ∈ (v.repr x).support, g i • v i, ?_⟩
  rw [← Algebra.smul_def,Finset.smul_sum]
  apply (v.linearCombination_repr x).symm.trans
  rw [Finsupp.linearCombination_apply,Finsupp.sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [smul_smul,← hg,Module.Basis.coord_apply]

variable [IsPrincipalIdealRing K]

/-- A proper divisor of an irreducible coefficient is a primitive vector. -/
theorem primitive {t : K} (ht : Irreducible t) {x y : R}
    (hxy : x*y = algebraMap K R t) (hy : ¬ IsUnit y) :
    ∃ f : R →ₗ[K] K, f x = 1 := by
  let ev : (R →ₗ[K] K) →ₗ[K] K :=
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let J : Ideal K := LinearMap.range ev
  let a := Submodule.IsPrincipal.generator J
  have hd : algebraMap K R a ∣ x := by
    apply coord_divisor
    intro f
    exact (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp (ev.mem_range_self f)
  have hdt : a ∣ t := reflect_dvd (R := R) (hd.trans ⟨y,hxy.symm⟩)
  have hu : IsUnit a := by
    rcases ht.dvd_iff.mp hdt with ha | ha
    · exact ha
    exfalso
    obtain ⟨z,hz⟩ := (map_dvd (algebraMap K R) ha.dvd).trans hd
    have hn : algebraMap K R t ≠ 0 := by
      intro h
      have ht0 : (0:K) ∣ t := reflect_dvd (R := R) (by rw [map_zero,h])
      exact ht.ne_zero (zero_dvd_iff.mp ht0)
    have hyz : z*y = 1 := by
      apply mul_left_cancel₀ hn
      rw [← mul_assoc,← hz,hxy,mul_one]
    exact hy (isUnit_of_mul_isUnit_right (show IsUnit (z*y) by rw [hyz]; exact isUnit_one))
  have h1 : (1:K) ∈ J := (Submodule.IsPrincipal.mem_iff_generator_dvd J).mpr hu.dvd
  exact LinearMap.mem_range.mp h1

end Free

/-- Every factor of a nonzero constant polynomial is constant. The substitution
Y ↦ (1-z)Y turns this into the polynomial orbit argument. -/
theorem constant_factors [IsDomain R] {x y : MvPolynomial σ R} {a : R}
    (ha : a ≠ 0) (hxy : x*y = C a) :
    x = C (eval 0 x) ∧ y = C (eval 0 y) := by
  let T : MvPolynomial σ R →+* Polynomial (MvPolynomial σ R) :=
    eval₂Hom (Polynomial.C.comp C) (fun i => Polynomial.C (X i) * (1 - Polynomial.X))
  have h0 : (Polynomial.evalRingHom 0).comp T = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [T,Polynomial.coe_evalRingHom]
    · intro i
      simp [T,Polynomial.coe_evalRingHom]
  have h1 : (Polynomial.evalRingHom 1).comp T = C.comp (eval 0) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [T,Polynomial.coe_evalRingHom]
    · intro i
      simp [T,Polynomial.coe_evalRingHom]
  have hn : x*y ≠ 0 := by rw [hxy]; exact (map_ne_zero_iff _ (C_injective σ R)).mpr ha
  have hf : T (x*y) = Polynomial.C (x*y) := by
    rw [hxy]
    simp [T]
  have h := Factors.orbit_constant T (fun p => DFunLike.congr_fun h0 p) hn hf
  have hc (p : MvPolynomial σ R) (hp : T p = Polynomial.C p) : p = C (eval 0 p) := by
    have he : (T p).eval 1 = C (eval 0 p) := DFunLike.congr_fun h1 p
    rwa [hp,Polynomial.eval_C] at he
  exact ⟨hc x h.1,hc y h.2⟩

variable [IsDomain R] [Module.Free K R] [IsPrincipalIdealRing K]

/-- For a compatible polynomial presentation every nontrivial splitting of the
distinguished irreducible supplies both coefficient tests. -/
theorem split (e : A ≃+* MvPolynomial σ R) (b : B ≃+* MvPolynomial σ K)
    (φ : B →+* A) (compat : ∀ r, e (φ r) = map (algebraMap K R) (b r))
    {t : B} {t₀ : K} (ht : b t = C t₀) (hi : Irreducible t₀)
    {x y : A} (hxy : x*y = φ t) (hx : ¬ IsUnit x) (hy : ¬ IsUnit y) :
    Detected φ x ∧ Detected φ y := by
  have hn : algebraMap K R t₀ ≠ 0 := by
    intro h
    have ht0 : (0:K) ∣ t₀ := reflect_dvd (R := R) (by rw [map_zero,h])
    exact hi.ne_zero (zero_dvd_iff.mp ht0)
  have he : e x * e y = C (algebraMap K R t₀) := by
    rw [← map_mul,hxy,compat,ht,map_C]
  obtain ⟨ex,ey⟩ := constant_factors hn he
  have hprod : eval 0 (e x) * eval 0 (e y) = algebraMap K R t₀ := by
    rw [← map_mul,he,eval_C]
  have nonunit (z : A) (ez : e z = C (eval 0 (e z))) (hz : ¬ IsUnit z) :
      ¬ IsUnit (eval 0 (e z)) := by
    intro hu
    have h : IsUnit (e z) := ez.symm ▸ hu.map C
    exact hz (by simpa using h.map e.symm)
  obtain ⟨f,hf⟩ := primitive hi hprod (nonunit _ ey hy)
  obtain ⟨g,hg⟩ := primitive hi ((mul_comm _ _).trans hprod) (nonunit _ ex hx)
  exact ⟨via_coeff e b φ compat ex f hf,via_coeff e b φ compat ey g hg⟩

end PeriodFactor.Detection
