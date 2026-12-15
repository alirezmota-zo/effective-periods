import BlockOrbit
import ReflectionPoint
import Mathlib.Data.Matrix.Basis

/-! # From algebraic to complex conjugators for a finite comparison

The entries of a conjugate are bilinear in the right motion and its inverse.
Apply the algebraic point lemma to the tuple of both matrices, and use linear
descent on the tensor of their coordinates. No density on complex points is
an input.
-/

noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion MvPolynomial Matrix
open NumericalBridge.DenseEuler NumericalBridge.ReflectionPoint
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

namespace Conjugator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private abbrev Slots (ι : Type) := (ι × ι) × (ι × ι)

private def mon {K : Type} [Field K] (U V : Matrix ι ι K) (j : Slots ι) : K :=
  U j.1.1 j.1.2 * V j.2.1 j.2.2

private def test (c : Slots ι → k) : MvPolynomial ((ι × ι) ⊕ (ι × ι)) k :=
  ∑ j, X (Sum.inl j.1) * X (Sum.inr j.2) * C (c j)

omit [DecidableEq ι] in
private theorem ev {K : Type} [Field K] [Algebra k K]
    (c : Slots ι → k) (U V : Matrix ι ι K) :
    aeval (pair U V) (test c) = ∑ j, mon U V j * algebraMap k K (c j) := by
  simp only [test, map_sum, map_mul, aeval_X, aeval_C, mon, pair, Sum.elim_inl, Sum.elim_inr]

private abbrev Sample (U V : Matrix ι ι ℂ) :=
  {p : Matrix ι ι k × Matrix ι ι k // Point (pair U V) (pair p.1 p.2)}

omit [DecidableEq ι] in
private theorem mon_mem (U V : Matrix ι ι ℂ) :
    mon U V ∈ Submodule.span ℂ (Set.range fun p : Sample U V =>
      mon (p.val.1.map (algebraMap k ℂ)) (p.val.2.map (algebraMap k ℂ))) := by
  have he : (fun p : Sample U V =>
      mon (p.val.1.map (algebraMap k ℂ)) (p.val.2.map (algebraMap k ℂ))) =
      fun p j => algebraMap k ℂ (mon p.val.1 p.val.2 j) := by
    funext p j
    simp only [mon, map_mul, Matrix.map_apply]
  rw [he]
  refine span_of_tests _ (fun p : Sample U V => mon p.val.1 p.val.2) ?_
  intro c hc
  rw [← ev c U V]
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  refine dense (1 : MvPolynomial ((ι × ι) ⊕ (ι × ι)) k) (by simp) _ ?_
  intro a ha _
  let r : Matrix ι ι k := fun i j => a (.inl (i,j))
  let s : Matrix ι ι k := fun i j => a (.inr (i,j))
  have he' : a = pair r s := by funext t; cases t <;> rfl
  rw [he'] at ha ⊢
  rw [ev]
  exact hc ⟨(r,s),ha⟩

private def recover (D M : Matrix ι ι ℂ) (x : Slots ι → ℂ) :=
  ∑ j : Slots ι, x j • ((D * single j.1.1 j.1.2 1 * D⁻¹) * M *
    (D * single j.2.1 j.2.2 1 * D⁻¹))

private theorem recover_mon (D M U V : Matrix ι ι ℂ) :
    recover D M (mon U V) = (D * U * D⁻¹) * M * (D * V * D⁻¹) := by
  have expand (A : Matrix ι ι ℂ) :
      ∑ i : ι × ι, A i.1 i.2 • (D * single i.1 i.2 1 * D⁻¹) = D * A * D⁻¹ := by
    simp only [← smul_mul_assoc _ _ D⁻¹, ← mul_smul_comm, smul_single, smul_eq_mul, mul_one,
      ← Finset.sum_mul, ← Finset.mul_sum, Fintype.sum_prod_type, Matrix.sum_sum_single]
    rw [Matrix.sum_sum_single (fun i j => A i j)]
    rfl
  conv_rhs => rw [← expand U, ← expand V]
  rw [recover,Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  simp only [mon, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (V _ _)]

/-- Membership in any complex vector space of matrices can be tested
on algebraic specializations of the right motion and its inverse. -/
theorem transfer (D M U V : Matrix ι ι ℂ)
    (W : Submodule ℂ (Matrix ι ι ℂ))
    (h : ∀ r s : Matrix ι ι k, Point (pair U V) (pair r s) →
      (D * r.map (algebraMap k ℂ) * D⁻¹) * M * (D * s.map (algebraMap k ℂ) * D⁻¹) ∈ W) :
    (D * U * D⁻¹) * M * (D * V * D⁻¹) ∈ W := by
  rw [← recover_mon]
  refine Submodule.span_induction (p := fun x _ => recover D M x ∈ W)
    ?_ ?_ ?_ ?_ (mon_mem U V)
  · rintro _ ⟨p,rfl⟩
    rw [recover_mon]
    exact h _ _ p.prop
  · simp [recover]
  · intro a b _ _ ha hb
    simpa only [recover, Pi.add_apply, add_smul, Finset.sum_add_distrib] using W.add_mem ha hb
  · intro c a _ ha
    simpa only [recover, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
      using W.smul_mem c ha

end Conjugator
namespace Block
variable {I : Type} (B : Block I)

/-- It suffices to sample the algebraic right conjugators for the
individual operators used in recovering field twists. -/
def Samples (i : I) : Prop :=
  ∀ y ∈ B.G, ∀ r : Matrix B.ι B.ι k,
    y.val * B.B.map P.val = B.B.map P.val * r.map (algebraMap k ℂ) →
    ∃ j : I, y * B.g i * y⁻¹ = B.g j

private theorem word_mul_mem {x y : Matrix B.ι B.ι ℂ}
    (hx : x ∈ Submodule.span ℂ (Set.range B.product))
    (hy : y ∈ Submodule.span ℂ (Set.range B.product)) :
    x*y ∈ Submodule.span ℂ (Set.range B.product) := by
  let W := Submodule.span ℂ (Set.range B.product)
  refine Submodule.span_induction (p := fun x _ => x*y ∈ W) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨l,rfl⟩
    refine Submodule.span_induction (p := fun z _ => B.product l*z ∈ W) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨r,rfl⟩
      apply Submodule.subset_span
      exact ⟨l++r,by simp [product]⟩
    · simp
    · intro a b _ _ ha hb
      rw [mul_add]
      exact W.add_mem ha hb
    · intro c a _ ha
      rw [mul_smul_comm]
      exact W.smul_mem c ha
  · simp
  · intro a b _ _ ha hb
    rw [add_mul]
    exact W.add_mem ha hb
  · intro c a _ ha
    rw [smul_mul_assoc]
    exact W.smul_mem c ha

/-- The span of positive words, including the empty word. -/
def wordAlg : Subalgebra ℂ (Matrix B.ι B.ι ℂ) where
  carrier := Submodule.span ℂ (Set.range B.product)
  zero_mem' := (Submodule.span ℂ (Set.range B.product)).zero_mem
  add_mem' := (Submodule.span ℂ (Set.range B.product)).add_mem
  mul_mem' := B.word_mul_mem
  one_mem' := Submodule.subset_span ⟨[],rfl⟩
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Submodule.span ℂ (Set.range B.product)).smul_mem c
      (Submodule.subset_span ⟨[],rfl⟩)

theorem word_gen (i : I) : (B.g i).val ∈ B.wordAlg :=
  Submodule.subset_span (s := Set.range B.product) ⟨[i],by simp [product]⟩

theorem conjugate_mem {i : I} (hs : B.Samples i) {y : (Matrix B.ι B.ι ℂ)ˣ} (hy : y ∈ B.G) :
    (y * B.g i * y⁻¹).val ∈ B.wordAlg := by
  let D := B.B.map P.val
  let U := D⁻¹ * y.val * D
  let V := D⁻¹ * (y⁻¹).val * D
  have hD := D.isUnit_iff_isUnit_det.mp B.orbit.unit
  have hu : y.val * D = D * U := by
    simp only [U, ← Matrix.mul_assoc, D.mul_nonsing_inv hD, Matrix.one_mul]
  have hv : (y⁻¹).val * D = D * V := by
    simp only [V, ← Matrix.mul_assoc, D.mul_nonsing_inv hD, Matrix.one_mul]
  have he : U * V = 1 := by
    apply B.orbit.unit.mul_right_inj.mp
    rw [← Matrix.mul_assoc, ← hu, Matrix.mul_assoc, ← hv, ← Matrix.mul_assoc, Units.mul_inv]
    simp [D]
  have uy : D * U * D⁻¹ = y.val := by
    rw [← hu,Matrix.mul_assoc,D.mul_nonsing_inv hD,Matrix.mul_one]
  have vy : D * V * D⁻¹ = (y⁻¹).val := by
    rw [← hv,Matrix.mul_assoc,D.mul_nonsing_inv hD,Matrix.mul_one]
  rw [Units.val_mul,Units.val_mul,← uy,← vy]
  apply Conjugator.transfer D (B.g i).val U V B.wordAlg.toSubmodule
  intro r s h
  have hrs := inverse_equation he h
  obtain ⟨a,ha,ea⟩ := specialize B.orbit ⟨y,hy,hu⟩ (IsUnit.of_mul_eq_one s hrs) h
  obtain ⟨j,hj⟩ := hs a ha r ea
  have er : D * r.map (algebraMap k ℂ) * D⁻¹ = a.val := by
    rw [← ea,Matrix.mul_assoc,D.mul_nonsing_inv hD,Matrix.mul_one]
  have es : D * s.map (algebraMap k ℂ) * D⁻¹ = (a⁻¹).val := by
    apply a.isUnit.mul_right_inj.mp
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ea,Matrix.mul_assoc D,← Matrix.map_mul,
      hrs,Matrix.map_one,Matrix.mul_one,D.mul_nonsing_inv hD,Units.mul_inv] <;> simp
  rw [er,es,← Units.val_mul,← Units.val_mul,hj]
  exact B.word_gen j
end Block
#print axioms Block.conjugate_mem
end PeriodFactor.Numbers
