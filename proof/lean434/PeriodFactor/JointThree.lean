import PeriodFactor.MatrixOrbit

/-!
# Simultaneous specialization of a matrix and two of its field translates

The three points must lie in the same locus, with two distinct off-diagonal
increments and five preserved entries. A single principal open in the
joint tuple retains both increments and all three determinants.
-/

namespace PeriodFactor.FiniteMotion
open MvPolynomial
set_option maxHeartbeats 800000

theorem joint_three (k : Type*) [Field k] [IsAlgClosed k]
    {K ι : Type*} [Field K] [Algebra k K] [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι K} {i m j : ι}
    (hu : IsUnit B) (σ η : K ≃ₐ[k] K)
    (s1 : σ (B i i) = B i i) (s2 : σ (B m m) = B m m) (s3 : σ (B m i) ≠ B m i)
    (t1 : η (B i i) = B i i) (t2 : η (B m m) = B m m) (t3 : η (B m i) = B m i)
    (t4 : η (B j m) ≠ B j m) :
    ∃ Q R S : Matrix ι ι k, Point (flat B) (flat Q) ∧ Point (flat B) (flat R) ∧
      Point (flat B) (flat S) ∧ IsUnit Q ∧ IsUnit R ∧ IsUnit S ∧
      R i i = Q i i ∧ R m m = Q m m ∧ R m i ≠ Q m i ∧
      S i i = Q i i ∧ S m m = Q m m ∧ S m i = Q m i ∧ S j m ≠ Q j m := by
  let I := (ι × ι) ⊕ (ι × ι) ⊕ (ι × ι)
  let a : ι × ι → I := Sum.inl
  let b : ι × ι → I := fun z => Sum.inr (Sum.inl z)
  let c : ι × ι → I := fun z => Sum.inr (Sum.inr z)
  let v : I → K := Sum.elim (flat B) (Sum.elim (flat (B.map σ)) (flat (B.map η)))
  let p : MvPolynomial I k :=
    rename a (detPoly ι k) * rename b (detPoly ι k) * rename c (detPoly ι k) *
      ((X (b (m,i)) - X (a (m,i))) * (X (c (j,m)) - X (a (j,m))))
  have hp : aeval v p ≠ 0 := by
    have hσ : IsUnit (B.map σ) := hu.map σ.toRingHom.mapMatrix
    have hη : IsUnit (B.map η) := hu.map η.toRingHom.mapMatrix
    unfold p
    rw [map_mul,map_mul,map_mul,map_mul,aeval_rename,aeval_rename,aeval_rename,
      eval_det,eval_det,eval_det,map_sub,map_sub,aeval_X,aeval_X,aeval_X,aeval_X]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (B.isUnit_iff_isUnit_det.mp hu).ne_zero
        ((B.map σ).isUnit_iff_isUnit_det.mp hσ).ne_zero)
      ((B.map η).isUnit_iff_isUnit_det.mp hη).ne_zero)
        (mul_ne_zero (sub_ne_zero.mpr s3) (sub_ne_zero.mpr t4))
  obtain ⟨u,huv,hn⟩ := exists_point p hp
  let Q := restore (u ∘ a)
  let R := restore (u ∘ b)
  let S := restore (u ∘ c)
  have he (r l : I) (e : v r = v l) : u r = u l := by
    have hz := huv (X r - X l) (by rwa [map_sub,aeval_X,aeval_X,sub_eq_zero])
    rwa [map_sub,aeval_X,aeval_X,sub_eq_zero] at hz
  have lift (d : ι × ι → I) (τ : K ≃ₐ[k] K) (ed : v ∘ d = τ ∘ flat B) :
      Point (flat B) (u ∘ d) := by
    intro f hf
    have ht := congrArg τ.toAlgHom hf
    rw [comp_aeval_apply,map_zero] at ht
    have eq := huv (rename d f) (by rw [aeval_rename,ed]; exact ht)
    rwa [aeval_rename] at eq
  unfold p at hn
  rw [map_mul,map_mul,map_mul,map_mul,aeval_rename,aeval_rename,aeval_rename,
    eval_det,eval_det,eval_det,map_sub,map_sub,aeval_X,aeval_X,aeval_X,aeval_X] at hn
  have hd := left_ne_zero_of_mul hn
  have hd' := left_ne_zero_of_mul hd
  have hi := right_ne_zero_of_mul hn
  exact ⟨Q,R,S,lift a (AlgEquiv.refl) rfl,lift b σ rfl,lift c η rfl,
    Q.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hd')),
    R.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hd')),
    S.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hd)),
    he (b (i,i)) (a (i,i)) s1,he (b (m,m)) (a (m,m)) s2,
    sub_ne_zero.mp (left_ne_zero_of_mul hi),
    he (c (i,i)) (a (i,i)) t1,he (c (m,m)) (a (m,m)) t2,he (c (m,i)) (a (m,i)) t3,
    sub_ne_zero.mp (right_ne_zero_of_mul hi)⟩

end PeriodFactor.FiniteMotion
