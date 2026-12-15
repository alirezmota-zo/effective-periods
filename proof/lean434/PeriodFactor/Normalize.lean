import PeriodFactor.Graded

/-!
# Constructing the scaling from a single polynomial family

Let H : A → D[X] be a polynomial family specializing to an embedding at 1
and sending τ to its image times X. We require only a linear projection
back to A which intertwines multiplication by τ on a space containing the
coefficients. No group identity for the polynomial family is needed.
-/
namespace PeriodFactor
open Polynomial
open scoped TensorProduct
noncomputable section
variable {A k D ι : Type*} [CommRing A] [Field k] [Algebra k A]
    [Field D] [Algebra k D] {τ : A}

structure Projection (k : Type*) [Field k] [Algebra k A] [Algebra k D]
    (τ : A) (j : A →+* D) (H : A →+* Polynomial D) where
  V : Submodule k D
  r : D →ₗ[k] A
  back : ∀ a, r (j a) = a
  closed : ∀ z ∈ V, z * j τ ∈ V
  linear_tau : ∀ z ∈ V, r (z * j τ) = r z * τ
  contains : ∀ a n, (H a).coeff n ∈ V

namespace Projection
variable {j : A →+* D} {H : A →+* Polynomial D} (R : Projection k τ j H)

def U (n : ℕ) : Submodule k D where
  carrier := {x | x * j τ ^ n ∈ R.V}
  add_mem' := by
    intro x y hx hy
    change (x+y) * _ ∈ R.V
    rw [add_mul]
    exact R.V.add_mem hx hy
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    change (c • x) * _ ∈ R.V
    rw [smul_mul_assoc]
    exact R.V.smul_mem _ hx

theorem monotone : Monotone R.U := by
  apply monotone_nat_of_le_succ
  intro n z hz
  change z * j τ ^ (n+1) ∈ R.V
  rw [pow_succ,← mul_assoc]
  exact R.closed _ hz

theorem linear_pow (z : D) (hz : z ∈ R.V) (n : ℕ) :
    R.r (z * j τ ^ n) = R.r z * τ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : z * j τ ^ n ∈ R.V :=
      R.monotone (Nat.zero_le n) (show z ∈ R.U 0 from by change z * _ ∈ R.V; simpa using hz)
    rw [pow_succ,← mul_assoc,R.linear_tau _ hm,ih,pow_succ,mul_assoc]

def normMap (k : Type*) [Field k] [Algebra k D] (z : D) :
    Polynomial D →+* D ⊗[k] Polynomial k :=
  Polynomial.eval₂RingHom
    (Algebra.TensorProduct.includeLeft : D →ₐ[k] D ⊗[k] Polynomial k).toRingHom
    (z⁻¹ ⊗ₜ[k] (X : Polynomial k))

theorem normMap_monomial (z c : D) (n : ℕ) :
    normMap k z (C c * X ^ n) = (c / z^n) ⊗ₜ[k] (X ^ n : Polynomial k) := by
  simp only [normMap,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X,
    AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.tmul_pow,Algebra.TensorProduct.tmul_mul_tmul,one_mul,inv_pow,div_eq_mul_inv]

theorem normMap_apply (z : D) (p : Polynomial D) :
    normMap k z p = ∑ n ∈ p.support, (p.coeff n / z^n) ⊗ₜ[k] (X ^ n : Polynomial k) := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => normMap_monomial _ _ _

variable (b : Module.Basis ι k D) (d : ι → ℕ)
  (hd : ∀ i n, b i ∈ R.U n → d i ≤ n)
  (hb : ∀ i n x, x ∈ R.U n → b.repr x i ≠ 0 → b i ∈ R.U n)
  (hm : ∀ i n, b i ∈ R.U n → b i ∈ R.U (d i))

def piece (z : D) (n : ℕ) (i : ι) : Polynomial k :=
  C (b.repr z i) * X ^ (n - d i)

def u (i : ι) := R.r (b i * j τ ^ d i)

private theorem sum_basis {s : Finset ι} {z : D}
    (hs : (b.repr z).support ⊆ s) :
    z = ∑ i ∈ s, b.repr z i • b i := by
  have h := (b.linearCombination_repr z).symm
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  exact h.trans (Finset.sum_subset hs (by intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi]))

include hd hb hm in
private theorem reconstruct_sum {n : ℕ} {z : D} (hz : z ∈ R.U n)
    {s : Finset ι} (hs : (b.repr z).support ⊆ s) :
    R.r (z * j τ ^ n) = ∑ i ∈ s, R.u b d i * aeval τ (piece b d z n i) := by
  conv_lhs => rw [sum_basis b hs,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hc : b.repr z i = 0
  · simp [piece,hc]
  have h := hb i n z hz hc
  have he : j τ ^ n = j τ ^ d i * j τ ^ (n - d i) :=
    (congrArg (j τ ^ ·) (Nat.add_sub_of_le (hd i n h)).symm).trans (pow_add _ _ _)
  rw [smul_mul_assoc,map_smul,he,← mul_assoc,R.linear_pow _ (hm i n h)]
  rw [piece,map_mul (aeval τ),aeval_C,map_pow,aeval_X,Algebra.smul_def,u,mul_left_comm]

include hd hb in
private theorem scaled_sum {n : ℕ} {z : D} (hz : z ∈ R.U n)
    {s : Finset ι} (hs : (b.repr z).support ⊆ s) :
    z ⊗ₜ[k] (X ^ n : Polynomial k) =
      ∑ i ∈ s, b i ⊗ₜ[k] (X ^ d i * piece b d z n i) := by
  conv_lhs => rw [sum_basis b hs,TensorProduct.sum_tmul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hc : b.repr z i = 0
  · simp [piece,hc]
  rw [TensorProduct.smul_tmul,Algebra.smul_def,Polynomial.algebraMap_eq,
    piece,mul_left_comm (X ^ d i),← pow_add,Nat.add_sub_of_le (hd i n (hb i n z hz hc))]

include hd hb hm in
theorem line_exists (ht : j τ ≠ 0) (hj : ∀ a, (H a).eval 1 = j a)
    (htau : H τ = C (j τ) * X)
    (hk : ∀ c : k, H (algebraMap k A c) = C (algebraMap k D c)) :
    Nonempty (Line k D ι τ) := by
  classical
  let g : A →ₐ[k] D ⊗[k] Polynomial k :=
    { (normMap k (j τ)).comp H with
      commutes' := by
        intro c
        change normMap k (j τ) (H (algebraMap k A c)) = _
        rw [hk]
        simp only [normMap,coe_eval₂RingHom,eval₂_C,AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom,Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.algebraMap_apply] }
  refine ⟨⟨b,R.u b d,d,g,?_,?_⟩⟩
  · change normMap k (j τ) (H τ) = _
    rw [htau,← pow_one X, normMap_monomial,pow_one,div_self ht,pow_one]
  · intro a
    let z := fun n => (H a).coeff n / j τ ^ n
    let s := (H a).support.biUnion fun n => (b.repr (z n)).support
    have hs (n : ℕ) (hn : n ∈ (H a).support) : (b.repr (z n)).support ⊆ s :=
      fun _ hi => Finset.mem_biUnion.mpr ⟨n,hn,hi⟩
    have he (n : ℕ) : z n * j τ ^ n = (H a).coeff n := div_mul_cancel₀ _ (pow_ne_zero _ ht)
    have hz (n : ℕ) : z n ∈ R.U n := by
      change z n * j τ ^ n ∈ R.V
      rw [he]
      exact R.contains _ _
    refine ⟨s,fun i => ∑ n ∈ (H a).support, piece b d (z n) n i,?_,?_⟩
    · have hsum : a = ∑ n ∈ (H a).support, R.r (z n * j τ ^ n) := by
        have h := (R.back a).symm
        rw [← hj,eval_eq_sum,Polynomial.sum] at h
        simpa only [one_pow,mul_one,map_sum,he] using h
      simp only [map_sum,Finset.mul_sum]
      refine hsum.trans ?_
      rw [Finset.sum_comm (s := s)]
      exact Finset.sum_congr rfl fun n hn => R.reconstruct_sum b d hd hb hm (hz n) (hs n hn)
    · change normMap k (j τ) (H a) = _
      rw [normMap_apply]
      simp only [Finset.mul_sum,TensorProduct.tmul_sum]
      rw [Finset.sum_comm (s := s)]
      exact Finset.sum_congr rfl fun n hn => R.scaled_sum b d hd hb (hz n) (hs n hn)
end Projection
end
end PeriodFactor
