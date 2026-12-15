import PeriodFactor.Countable
import PeriodFactor.Orbit
import PeriodFactor.Ideal
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# One point separating an entire tensor square

Countability makes it possible to embed both factors at once in ℂ while
keeping the first inclusion fixed. This is a statement about abstract field
embeddings. The new embedding need not preserve the numerical period ring.
-/

noncomputable section
namespace PeriodFactor.CM
open Cardinal TensorProduct

/-- A countable domain extension embeds in any uncountable algebraically
closed field in which its countable base has already been embedded. -/
theorem embed_countable_extension (R S L : Type)
    [CommRing R] [IsDomain R] [Countable R] [CommRing S] [IsDomain S] [Countable S]
    [Field L] [IsAlgClosed L] [Uncountable L]
    [Algebra R S] [FaithfulSMul R S] [Algebra R L] [FaithfulSMul R L] :
    ∃ f : S →ₐ[R] L, Function.Injective f := by
  obtain ⟨x,hx⟩ := exists_isTranscendenceBasis R S
  obtain ⟨y,hy⟩ := exists_isTranscendenceBasis R L
  have hl : ℵ₀ < #L := aleph0_lt_mk_iff.mpr inferInstance
  have hs : #L = #y := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hy (mk_le_aleph0_iff.mpr inferInstance) hl
  have he : #x ≤ #y := (mk_le_aleph0_iff.mpr inferInstance).trans (hl.le.trans_eq hs)
  obtain ⟨e⟩ := (show Nonempty (x ↪ y) from he)
  let A := Algebra.adjoin R (Set.range ((↑) : x → S))
  let f : A →ₐ[R] L := (MvPolynomial.aeval (fun i : x => (e i : L))).comp
    hx.1.aevalEquiv.symm.toAlgHom
  have hm : Function.Injective (MvPolynomial.aeval (R := R) (fun i : x => (e i : L))) :=
    hy.1.comp e e.injective
  have hf : Function.Injective f :=
    fun _ _ heq => hx.1.aevalEquiv.symm.injective (hm heq)
  letI : Algebra A L := f.toRingHom.toAlgebra
  letI : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  letI : Module.IsTorsionFree A L := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  letI : Algebra.IsAlgebraic A S := hx.isAlgebraic
  let g : S →ₐ[A] L := IsAlgClosed.lift
  refine ⟨g.restrictScalars R,?_⟩
  suffices Function.Injective g by exact this
  refine (injective_iff_map_eq_zero g).mpr fun s hz => ?_
  by_contra hn
  obtain ⟨r,hr,hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) s).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hn)
  have h := map_dvd g hd
  rw [hz,zero_dvd_iff,g.commutes] at h
  exact hr ((map_eq_zero_iff (algebraMap A L) hf).mp h)

theorem countable_tensor (k A B : Type) [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [Countable A] [Countable B] : Countable (A ⊗[k] B) := by
  let f (l : List (A × B)) := (l.map (fun p => p.1 ⊗ₜ[k] p.2)).sum
  have hf : Function.Surjective f := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨[],rfl⟩
    | tmul a b => exact ⟨[(a,b)],by simp [f]⟩
    | add z w hz hw =>
      obtain ⟨l,rfl⟩ := hz
      obtain ⟨m,rfl⟩ := hw
      exact ⟨l ++ m,by simp [f]⟩
  exact hf.countable


/-- A single point of the second copy makes evaluation on the tensor square
injective with the first point kept equal to the original inclusion. -/
theorem independent_point {k L : Type} [Field k] [IsAlgClosed k] [Field L] [IsAlgClosed L]
    [Uncountable L] [Algebra k L] (A : Type) [CommRing A] [IsDomain A] [Countable A]
    [Algebra k A] [Algebra A L] [IsScalarTower k A L] [FaithfulSMul A L] :
    ∃ g : A →ₐ[k] L, Function.Injective
      (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k A L) g (fun _ _ => Commute.all _ _)) := by
  letI : IsDomain (A ⊗[k] A) := IdealTransfer.tensor_domain
  letI : Countable (A ⊗[k] A) := countable_tensor k A A
  let m : A ⊗[k] A →ₐ[A] A := Algebra.TensorProduct.lift
    (AlgHom.id A A) (AlgHom.id k A) (fun _ _ => Commute.all _ _)
  letI : Module.IsTorsionFree A (A ⊗[k] A) := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (show Function.LeftInverse m (algebraMap A (A ⊗[k] A)) from m.commutes).injective
  obtain ⟨f,hf⟩ := embed_countable_extension A (A ⊗[k] A) L
  let g : A →ₐ[k] L := (f.restrictScalars k).comp Algebra.TensorProduct.includeRight
  refine ⟨g,?_⟩
  have eq : Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k A L) g (fun _ _ => Commute.all _ _) =
      f.restrictScalars k := by
    apply Algebra.TensorProduct.ext
    · rw [Algebra.TensorProduct.lift_comp_includeLeft]
      exact AlgHom.ext fun a => (f.commutes a).symm
    · rw [Algebra.TensorProduct.lift_comp_includeRight]
      rfl
  rw [eq]
  exact hf

end PeriodFactor.CM

namespace PeriodFactor.Numbers
open TensorProduct Cardinal CM

/-- A second complex realization of the numerical ring that is linearly
disjoint from the given one over the algebraic numbers. -/
theorem independent_period_point :
    ∃ g : P →ₐ[k] ℂ, Function.Injective
      (Algebra.TensorProduct.lift P.val g (fun _ _ => Commute.all _ _)) := by
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  letI : Uncountable ℂ := aleph0_lt_mk_iff.mp (by rw [mk_complex]; exact aleph0_lt_continuum)
  letI : Countable P := countable_P
  exact independent_point (k := k) (L := ℂ) P

end PeriodFactor.Numbers

namespace PeriodFactor.CM
open TensorProduct
variable {k L : Type} [Field k] [Field L] [Algebra k L]
  {A : Subalgebra k L} {g : A →ₐ[k] L}
  (hg : Function.Injective (Algebra.TensorProduct.lift A.val g (fun _ _ => Commute.all _ _)))

include hg in
theorem independent_point_injective : Function.Injective g := by
  intro a b h
  have he : (1 : A) ⊗ₜ[k] a = (1 : A) ⊗ₜ[k] b := by
    apply hg
    rw [Algebra.TensorProduct.lift_tmul,Algebra.TensorProduct.lift_tmul,h]
  have hm := congrArg (Algebra.TensorProduct.lift A.val A.val (fun _ _ => Commute.all _ _)) he
  rw [Algebra.TensorProduct.lift_tmul,Algebra.TensorProduct.lift_tmul,map_one,one_mul,one_mul] at hm
  exact Subtype.ext hm

include hg in
theorem independent_cross_iff (a b : A) (hb : b ≠ 0) :
    (a : L) * g b = (b : L) * g a ↔ ∃ u : k, a = algebraMap k A u * b := by
  constructor
  · intro h
    apply scalar_of_swap hb
    apply hg
    rw [Algebra.TensorProduct.lift_tmul,Algebra.TensorProduct.lift_tmul]
    exact h
  · rintro ⟨u,rfl⟩
    change A.val (algebraMap k A u * b) * g b = A.val b * g (algebraMap k A u * b)
    rw [map_mul,map_mul,A.val.commutes,g.commutes,mul_assoc,mul_left_comm]

end PeriodFactor.CM


namespace PeriodFactor.Numbers
open TensorProduct CM

/-- One auxiliary realization of P in ℂ. No preservation of P is asserted. -/
def genericPoint : P →ₐ[k] ℂ := independent_period_point.choose

theorem genericPoint_tensor_injective : Function.Injective
    (Algebra.TensorProduct.lift P.val genericPoint (fun _ _ => Commute.all _ _)) :=
  independent_period_point.choose_spec

theorem genericPoint_injective : Function.Injective genericPoint :=
  independent_point_injective genericPoint_tensor_injective

/-- This one injection simultaneously detects every nonscalar ratio. -/
theorem genericPoint_cross_iff (a b : P) (hb : b ≠ 0) :
    (a : ℂ) * genericPoint b = (b : ℂ) * genericPoint a ↔ ∃ u : k, a = algebraMap k P u * b :=
  independent_cross_iff genericPoint_tensor_injective a b hb

/-- The target of approximation is fixed once and for all, independently
of the curves. Approximation is only required for two entries at a time. -/
theorem ratioTest_of_generic_pair {D I : Type} [CommRing D] {ι : P →+* D}
    {U : I → P →+* Polynomial P} {T : Galois.Γ → P →+* Polynomial D}
    (h : ∀ a b : P, (genericPoint a,genericPoint b) ∈
      closure {p : ℂ × ℂ | ∃ g, Reach P.val ι U T g ∧ (g a,g b) = p}) :
    RatioTest k ι U T := by
  intro a b _ hb hu ht
  apply (genericPoint_cross_iff a b hb).mp
  have hc : IsClosed {p : ℂ × ℂ | (a : ℂ) * p.2 = (b : ℂ) * p.1} :=
    isClosed_eq (continuous_const.mul continuous_snd) (continuous_const.mul continuous_fst)
  refine closure_minimal ?_ hc (h a b)
  rintro _ ⟨g,hg,rfl⟩
  exact hg.cross hb hu ht

end PeriodFactor.Numbers
