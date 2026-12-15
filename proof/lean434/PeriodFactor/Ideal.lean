module
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.FiniteType
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Prime ideals under extension of polynomial coefficients

The argument first proves integrality of a tensor product of domains over an
algebraically closed field. For a putative pair of nonzero zero divisors, choose
a finite type coefficient subalgebra containing the terms of both. Specialize a
nonzero coordinate of each factor simultaneously at one rational point. The
product then vanishes in the original domain, a contradiction.

This is a direct proof of the case of Stacks Project tags 0FWF and 09P9 used
here. Extension of a polynomial ideal is computed as a kernel. Its contraction
uses only field linear algebra and does not require algebraic closedness.
-/

public section
noncomputable section
open scoped TensorProduct
open MvPolynomial

namespace PeriodFactor
namespace IdealTransfer

variable {k A B R : Type*} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]

private def push (A : Type*) [CommRing A] [Algebra k A] (f : B →ₐ[k] R) :
    A ⊗[k] B →ₐ[k] A ⊗[k] R :=
  Algebra.TensorProduct.map (AlgHom.id k A) f

private theorem finite_lift (x : A ⊗[k] R) :
    ∃ s : Finset R, ∀ T : Subalgebra k R, (∀ r ∈ s, r ∈ T) →
      ∃ x' : A ⊗[k] T, push A T.val x' = x := by
  classical
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun _ _ => ⟨0, map_zero _⟩⟩
  | tmul a r =>
    refine ⟨{r}, fun T h => ⟨a ⊗ₜ[k] (⟨r, h r (by simp)⟩ : T), ?_⟩⟩
    simp [push]
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun T h => ?_⟩
    obtain ⟨u, hu⟩ := hs T fun z hz => h z (Finset.mem_union_left _ hz)
    obtain ⟨v, hv⟩ := ht T fun z hz => h z (Finset.mem_union_right _ hz)
    exact ⟨u + v, by rw [map_add, hu, hv]⟩

private theorem coord_push {ι : Type*} [DecidableEq ι] (e : Module.Basis ι k A)
    (f : B →ₐ[k] R) (x : A ⊗[k] B) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft e (push A f x) i =
      f (TensorProduct.equivFinsuppOfBasisLeft e x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [push]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

private theorem coord_ne {ι : Type*} [DecidableEq ι] (e : Module.Basis ι k A) {x : A ⊗[k] B}
    (hx : x ≠ 0) : ∃ i, TensorProduct.equivFinsuppOfBasisLeft e x i ≠ 0 := by
  by_contra! h
  apply hx
  apply (TensorProduct.equivFinsuppOfBasisLeft e).injective
  ext i
  simp [h i]

private theorem push_injective (f : B →ₐ[k] R) (hf : Function.Injective f) :
    Function.Injective (push A f) := by
  classical
  let e := Module.Free.chooseBasis k A
  intro x y h
  apply (TensorProduct.equivFinsuppOfBasisLeft e).injective
  ext i
  apply hf
  rw [← coord_push, ← coord_push, h]

private theorem tensor_domain_aux [IsDomain A] [IsDomain R]
    (point : ∀ T : Subalgebra k R, Algebra.FiniteType k T → ∀ t : T, t ≠ 0 →
       ∃ f : T →ₐ[k] k, f t ≠ 0) : IsDomain (A ⊗[k] R) := by
  classical
  let e := Module.Free.chooseBasis k A
  haveI : Nontrivial (A ⊗[k] R) := by
    exact (TensorProduct.equivFinsuppOfBasisLeft (N := R) e).symm.injective.nontrivial
  haveI : NoZeroDivisors (A ⊗[k] R) := by
    constructor
    intro x y hxy
    by_contra! h
    obtain ⟨s, hs⟩ := finite_lift x
    obtain ⟨t, ht⟩ := finite_lift y
    let T := Algebra.adjoin k (↑(s ∪ t) : Set R)
    have htfin : Algebra.FiniteType k T :=
      Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet (s ∪ t))
    obtain ⟨u, hu⟩ := hs T fun r hr =>
      Algebra.subset_adjoin (show r ∈ s ∪ t from Finset.mem_union_left _ hr)
    obtain ⟨v, hv⟩ := ht T fun r hr =>
      Algebra.subset_adjoin (show r ∈ s ∪ t from Finset.mem_union_right _ hr)
    have huv : u * v = 0 := by
      apply push_injective T.val (fun _ _ heq => Subtype.ext heq)
      rw [map_mul, hu, hv, hxy, map_zero]
    obtain ⟨i, hi⟩ := coord_ne e (x := u) (by
      intro heq
      exact h.1 (hu.symm.trans (by rw [heq, map_zero])))
    obtain ⟨j, hj⟩ := coord_ne e (x := v) (by
      intro heq
      exact h.2 (hv.symm.trans (by rw [heq, map_zero])))
    obtain ⟨f, hf⟩ := point T htfin _ (mul_ne_zero hi hj)
    rw [map_mul, ← coord_push, ← coord_push] at hf
    let g := (Algebra.TensorProduct.rid k k A).toAlgHom.comp (push A f)
    have hg : g u * g v = 0 := by rw [← map_mul, huv, map_zero]
    apply hf
    rcases mul_eq_zero.mp hg with hgu | hgv
    · have hu' : push A f u = 0 := (Algebra.TensorProduct.rid k k A).injective
        (hgu.trans (map_zero _).symm)
      simp [hu']
    · have hv' : push A f v = 0 := (Algebra.TensorProduct.rid k k A).injective
        (hgv.trans (map_zero _).symm)
      simp [hv']
  exact NoZeroDivisors.to_isDomain _

/-- Every nonzero function on a finite type integral affine variety survives at
a rational point over an algebraically closed field. -/
private theorem point_exists [IsAlgClosed k] [IsDomain B] [Algebra.FiniteType k B]
    (b : B) (hb : b ≠ 0) : ∃ f : B →ₐ[k] k, f b ≠ 0 := by
  obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k B)
  obtain ⟨a, rfl⟩ := hp b
  haveI : (RingHom.ker p.toRingHom).IsPrime := RingHom.ker_isPrime _
  have ha : a ∉ vanishingIdeal k (zeroLocus k (RingHom.ker p.toRingHom)) := by
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
    exact hb
  rw [mem_vanishingIdeal_iff] at ha
  push Not at ha
  obtain ⟨x, hx, hax⟩ := ha
  have hle : RingHom.ker p.toRingHom ≤ RingHom.ker (aeval (R := k) x).toRingHom :=
    fun q hq => hx q hq
  exact ⟨p.liftOfSurjective hp (aeval x) hle, by rw [AlgHom.liftOfSurjective_apply]; exact hax⟩

/-- Tensor products of integral algebras over an algebraically closed field are integral.
Neither algebra has to be finitely generated. -/
theorem tensor_domain [IsAlgClosed k] [IsDomain A] [IsDomain R] :
    IsDomain (A ⊗[k] R) :=
  tensor_domain_aux fun T hT t ht => by
    letI : Algebra.FiniteType k T := hT
    exact point_exists t ht

variable {σ : Type*}
attribute [local instance 2000] Semiring.toNonAssocSemiring

/-- Compute the kernel after adjoining coefficients. -/
private theorem extension_ker (I : Ideal (MvPolynomial σ k)) :
    ∃ F : MvPolynomial σ R →+* (MvPolynomial σ k ⧸ I) ⊗[k] R,
      I.map (MvPolynomial.map (algebraMap k R)) = RingHom.ker F ∧
      ∀ p, F (MvPolynomial.map (algebraMap k R) p) =
        (Ideal.Quotient.mk I p) ⊗ₜ[k] (1 : R) := by
  let Q := MvPolynomial σ k ⧸ I
  let J := I.map (MvPolynomial.map (algebraMap k R))
  let L : Q →ₐ[k] Q ⊗[k] R := Algebra.TensorProduct.includeLeft
  let U : R →ₐ[k] Q ⊗[k] R := Algebra.TensorProduct.includeRight
  let F : MvPolynomial σ R →+* Q ⊗[k] R :=
    MvPolynomial.eval₂Hom U.toRingHom (fun i => L (Ideal.Quotient.mk I (X i)))
  have hF : F.comp (MvPolynomial.map (algebraMap k R)) =
      L.toRingHom.comp (Ideal.Quotient.mk I) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, MvPolynomial.map_C, F, eval₂Hom_C]
      exact (U.commutes c).trans (L.commutes c).symm
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.map_X, F, eval₂Hom_X']
      rfl
  refine ⟨F, le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_,
    fun p => DFunLike.congr_fun hF p⟩
  · intro p hp
    change F.comp (MvPolynomial.map (algebraMap k R)) p = 0
    rw [hF, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  · let H : MvPolynomial σ k →ₐ[k] (MvPolynomial σ R ⧸ J) :=
      (Ideal.Quotient.mkₐ k J).comp (MvPolynomial.mapAlgHom (Algebra.ofId k R))
    have hH : ∀ p ∈ I, H p = 0 := by
      intro p hp
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap k R)) hp)
    let l : Q →ₐ[k] (MvPolynomial σ R ⧸ J) := Ideal.Quotient.liftₐ I H hH
    let r : R →ₐ[k] (MvPolynomial σ R ⧸ J) := IsScalarTower.toAlgHom k R _
    let G : Q ⊗[k] R →ₐ[k] (MvPolynomial σ R ⧸ J) :=
      Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)
    have hG : G.toRingHom.comp F = Ideal.Quotient.mk J := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, F, eval₂Hom_C]
        change G (1 ⊗ₜ[k] c) = _
        rw [show G (1 ⊗ₜ[k] c) = l 1 * r c from rfl, map_one, one_mul]
        rfl
      · intro i
        simp only [RingHom.comp_apply, F, eval₂Hom_X']
        change G ((Ideal.Quotient.mk I (X i)) ⊗ₜ[k] (1 : R)) = _
        rw [show G ((Ideal.Quotient.mk I (X i)) ⊗ₜ[k] (1 : R)) =
            l (Ideal.Quotient.mk I (X i)) * r 1 from rfl, map_one, mul_one]
        change Ideal.Quotient.mk J (MvPolynomial.map (algebraMap k R) (X i)) = _
        rw [MvPolynomial.map_X]
    intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mk J p = 0
    rw [← hG, RingHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]

end IdealTransfer

variable {k R σ : Type*} [Field k] [CommRing R] [Algebra k R]

/-- Extension and contraction recover *every* ideal over a field. -/
theorem contract_baseChange [Nontrivial R] (I : Ideal (MvPolynomial σ k)) :
    (I.map (MvPolynomial.map (algebraMap k R))).comap
      (MvPolynomial.map (algebraMap k R)) = I := by
  obtain ⟨F, hF, h⟩ := IdealTransfer.extension_ker (R := R) I
  apply le_antisymm
  · intro p hp
    rw [hF] at hp
    change F (MvPolynomial.map (algebraMap k R) p) = 0 at hp
    rw [h p] at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (Algebra.TensorProduct.rid k k (MvPolynomial σ k ⧸ I)).symm.injective
    apply IdealTransfer.push_injective (Algebra.ofId k R) (algebraMap k R).injective
    simpa only [map_zero, Algebra.TensorProduct.rid_symm_apply, IdealTransfer.push,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one] using hp
  · exact Ideal.map_le_iff_le_comap.mp le_rfl

/-- A prime ideal of a polynomial ring in arbitrarily many variables over an
algebraically closed field remains prime after extending coefficients to any domain. -/
theorem prime_baseChange [IsAlgClosed k] [IsDomain R] (I : Ideal (MvPolynomial σ k))
    [I.IsPrime] : (I.map (MvPolynomial.map (algebraMap k R))).IsPrime := by
  obtain ⟨F, hF, _⟩ := IdealTransfer.extension_ker (R := R) I
  haveI : IsDomain ((MvPolynomial σ k ⧸ I) ⊗[k] R) := IdealTransfer.tensor_domain
  rw [hF]
  exact RingHom.ker_isPrime F

variable {A : Type*} [CommRing A]

/-- Contracting along the coordinates of an arbitrary polynomial presentation. -/
theorem contract_baseChange_equiv [Nontrivial R] (e : MvPolynomial σ R ≃+* A)
    (I : Ideal (MvPolynomial σ k)) :
    (I.map (e.toRingHom.comp (MvPolynomial.map (algebraMap k R)))).comap
      (e.toRingHom.comp (MvPolynomial.map (algebraMap k R))) = I := by
  rw [← Ideal.map_map, ← Ideal.comap_comap,
    Ideal.comap_map_of_bijective e.toRingHom e.bijective]
  exact contract_baseChange I

/-- Primality in an arbitrary polynomial presentation over a domain. -/
theorem prime_baseChange_equiv [IsAlgClosed k] [IsDomain R]
    (e : MvPolynomial σ R ≃+* A) (I : Ideal (MvPolynomial σ k)) [I.IsPrime] :
    (I.map (e.toRingHom.comp (MvPolynomial.map (algebraMap k R)))).IsPrime := by
  rw [← Ideal.map_map]
  haveI : (I.map (MvPolynomial.map (algebraMap k R))).IsPrime := prime_baseChange I
  exact Ideal.map_isPrime_of_equiv e

end PeriodFactor
