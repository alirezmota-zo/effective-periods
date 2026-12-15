import PeriodFactor.Primitive

/-!
# A reduction to data on the single polynomial line

Only the coefficient algebra is expanded in weights. The expansion is allowed
in a larger domain, with an additive reconstruction back in the original ring.
Transport supplies all other polynomial variables. The zero fibre is treated
by primitivity over a PID, not by a hypothesis on how its ideals behave.
-/
namespace PeriodFactor
open MvPolynomial
open scoped TensorProduct
noncomputable section

variable {k A D ι σ Γ : Type*} [Field k] [CommRing A] [Algebra k A]
    [CommRing D] [Algebra k D] {τ : A} {y : σ → A}

/-- One-variable data, with no dependence on a choice of other coordinates.
A homogeneous basis in a scalar extension, together with a linear retraction,
is allowed. The elements u i reconstruct coefficients and need not be independent. -/
structure Line (k D ι : Type*) [Field k] [Algebra k A] [CommRing D] [Algebra k D] (τ : A) where
  b : Module.Basis ι k D
  u : ι → A
  d : ι → ℕ
  g : A →ₐ[k] D ⊗[k] Polynomial k
  g_tau : g τ = 1 ⊗ₜ[k] Polynomial.X
  expand : ∀ a, ∃ (s : Finset ι) (p : ι → Polynomial k),
    a = ∑ i ∈ s, u i * Polynomial.aeval τ (p i) ∧
    g a = ∑ i ∈ s, b i ⊗ₜ[k] (Polynomial.X ^ d i * p i)

namespace Line
variable (L : Line k D ι τ) (T : Transport y)
  (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
  (ht : T.rev τ = C τ)

def change (k D σ : Type*) [Field k] [CommRing D] [Algebra k D] :
    D ⊗[k] Polynomial k →ₐ[k] D ⊗[k] Poly σ k :=
  Algebra.TensorProduct.map (AlgHom.id k D) (Polynomial.aeval (X none : Poly σ k))

def lift : A →+* D ⊗[k] Poly σ k :=
  (eval₂Hom ((change k D σ).toRingHom.comp (L.g.toRingHom.comp T.base.subtype))
    (fun i => 1 ⊗ₜ[k] (X (some i) : Poly σ k))).comp T.encode

theorem lift_base (r : T.base) : L.lift T r = change k D σ (L.g r) := by
  rw [lift, RingHom.comp_apply, T.encode_base, eval₂Hom_C]
  rfl

theorem lift_var (i : σ) : L.lift T (y i) = 1 ⊗ₜ[k] (X (some i) : Poly σ k) := by
  rw [lift, RingHom.comp_apply,T.encode_y,eval₂Hom_X']

include hs ht in
theorem lift_present (p : Poly σ k) :
    L.lift T (present k τ y p) = 1 ⊗ₜ[k] p := by
  have e : (L.lift T).comp (present k τ y).toRingHom =
      (Algebra.TensorProduct.includeRight : Poly σ k →ₐ[k] D ⊗[k] Poly σ k).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change L.lift T (present k τ y (C c)) = _
      rw [algHom_C]
      have hr : algebraMap k A c ∈ T.base := T.mem_base_of_fixed (hs c)
      rw [L.lift_base T ⟨_, hr⟩]
      change change k D σ (L.g (algebraMap k A c)) = _
      rw [AlgHom.commutes, AlgHom.commutes]
      exact (Algebra.TensorProduct.includeRight : Poly σ k →ₐ[k] D ⊗[k] Poly σ k).commutes c |>.symm
    · intro i
      change L.lift T (present k τ y (X i)) = 1 ⊗ₜ[k] X i
      cases i with
      | none =>
        rw [present_none,L.lift_base T ⟨_,T.mem_base_of_fixed ht⟩]
        change change k D σ (L.g τ) = _
        rw [L.g_tau,change,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,Polynomial.aeval_X]
      | some j => rw [present_some,L.lift_var]
  exact DFunLike.congr_fun e p

/-- Substitution of zero after encoding is a retraction. Merely setting
the parameter of the forward transformation to zero need not give identity. -/
def retract : A →+* A := T.base.subtype.comp ((eval 0).comp T.encode)

theorem retract_base (r : T.base) : retract T r = r := by
  rw [retract, RingHom.comp_apply,RingHom.comp_apply,T.encode_base,eval_C]
  rfl

/-- Apply the retraction to any reconstructing elements. -/
def reconstruct (i : ι) : A := (retract T) (L.u i)

def HasExpansion (a : A) : Prop :=
  ∃ (s : Finset ι) (p : ι → Poly σ k),
    (∀ i, i ∉ s → p i = 0) ∧
    a = ∑ i ∈ s, L.reconstruct T i * present k τ y (p i) ∧
    L.lift T a = ∑ i ∈ s, L.b i ⊗ₜ[k] (X none ^ L.d i * p i)

include hs ht in
private theorem center_eval (p : Polynomial k) :
    (retract T) (Polynomial.aeval τ p) =
      present k τ y (Polynomial.aeval (X none : Poly σ k) p) := by
  have he : (retract T).comp (Polynomial.aeval (R := k) τ).toRingHom =
      (present k τ y).toRingHom.comp (Polynomial.aeval (X none : Poly σ k)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      change (retract T) (Polynomial.aeval τ (Polynomial.C c)) =
        present k τ y (Polynomial.aeval (X none : Poly σ k) (Polynomial.C c))
      rw [Polynomial.aeval_C, Polynomial.aeval_C, AlgHom.commutes]
      exact retract_base T ⟨_,T.mem_base_of_fixed (hs c)⟩
    · change (retract T) (Polynomial.aeval τ (Polynomial.X : Polynomial k)) =
        present k τ y (Polynomial.aeval (X none : Poly σ k) Polynomial.X)
      rw [Polynomial.aeval_X,Polynomial.aeval_X,present_none]
      exact retract_base T ⟨_,T.mem_base_of_fixed ht⟩
  exact DFunLike.congr_fun he p

include hs ht in
theorem expand_base (r : T.base) : L.HasExpansion T r := by
  classical
  obtain ⟨s,p,ha,hg⟩ := L.expand r
  let q := fun i => Polynomial.aeval (X none : Poly σ k) (p i)
  refine ⟨s,fun i => if i ∈ s then q i else 0, fun i hi => if_neg hi,?_,?_⟩
  · have h := congrArg (retract T) ha
    have hc := retract_base T r
    rw [hc,map_sum] at h
    refine h.trans (Finset.sum_congr rfl ?_)
    intro i hi
    dsimp only
    rw [if_pos hi,map_mul,center_eval T hs ht]
    rfl
  · rw [L.lift_base,hg,map_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    dsimp only
    rw [if_pos hi,change,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
      map_mul,map_pow,Polynomial.aeval_X]

theorem expand_add {a b : A} (ha : L.HasExpansion T a) (hb : L.HasExpansion T b) :
    L.HasExpansion T (a+b) := by
  classical
  obtain ⟨s,p,hp,hap,hgp⟩ := ha
  obtain ⟨t,q,hq,hbq,hgq⟩ := hb
  refine ⟨s ∪ t,fun i => p i + q i,?_,?_,?_⟩
  · intro i hi
    dsimp only
    rw [hp _ (fun h => hi (Finset.mem_union_left t h)),hq _ (fun h => hi (Finset.mem_union_right s h)),add_zero]
  · rw [hap,hbq]
    simp only [map_add,mul_add,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·)
      (Finset.sum_subset Finset.subset_union_left (by intro i _ hi; simp [hp i hi]))
      (Finset.sum_subset Finset.subset_union_right (by intro i _ hi; simp [hq i hi]))
  · rw [map_add,hgp,hgq]
    simp only [mul_add,TensorProduct.tmul_add,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·)
      (Finset.sum_subset Finset.subset_union_left (by intro i _ hi; simp [hp i hi]))
      (Finset.sum_subset Finset.subset_union_right (by intro i _ hi; simp [hq i hi]))

theorem expand_mul {a : A} (ha : L.HasExpansion T a) (j : σ) :
    L.HasExpansion T (a * y j) := by
  obtain ⟨s,p,hp,hap,hgp⟩ := ha
  refine ⟨s,fun i => p i * X (some j),fun i hi => by simp only [hp i hi,zero_mul],?_,?_⟩
  · rw [hap,Finset.sum_mul]
    simp only [map_mul,present_some,mul_assoc]
  · rw [map_mul,hgp,L.lift_var,Finset.sum_mul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,mul_assoc]

include hs ht in
theorem expand_all (a : A) : L.HasExpansion T a := by
  rw [← T.decode_encode a]
  induction T.encode a using MvPolynomial.induction_on with
  | C r => rw [T.decode_C]; exact L.expand_base T hs ht r
  | add p q hp hq => rw [map_add]; exact L.expand_add T hp hq
  | mul_X p j hp => rw [map_mul,T.decode_X]; exact L.expand_mul T hp j

variable [IsDomain A] [Nonempty Γ]

def scaling (S : CM.System τ Γ)
    (hfree : letI := (Polynomial.aeval (R := k) (⟨τ,T.mem_base_of_fixed ht⟩ : T.coeffs hs)).toRingHom.toAlgebra
             Module.Free (Polynomial k) (T.coeffs hs)) :
    Scaling k D ι (present k τ y).toRingHom (X none) where
  basis := L.b
  F := L.lift T
  base := L.lift_present T hs ht
  expand a := by
    obtain ⟨s,p,_,ha,hg⟩ := L.expand_all T hs ht a
    exact ⟨s,L.reconstruct T,p,L.d,ha,hg⟩
  split := Detection.transport_split S T hs ht hfree

end Line
end
end PeriodFactor
