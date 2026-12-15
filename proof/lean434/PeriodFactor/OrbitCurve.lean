import PeriodFactor.OrbitTables
import PeriodFactor.CurveDescent
import PeriodFactor.SingleCurve

/-!
# A global Tate curve from twisted comparison matrices

Separate a countable scalar algebra from the numerical ring by a single
field automorphism. Powers of the matrix at 2 supply all interpolation
points. Coefficients can involve arbitrary finite products. No bound
on the degrees, uniform over the generators, is needed.
-/

noncomputable section
namespace PeriodFactor.Numbers
open Cardinal TensorProduct OrbitDegree LocalizedContraction
namespace OrbitCurve

private theorem match_embeddings (R A B : Type)
    [CommRing R] [IsDomain R] [Countable R] [Field A] [Field B]
    [IsAlgClosed A] [IsAlgClosed B] [Algebra R A] [Algebra R B]
    [FaithfulSMul R A] [FaithfulSMul R B]
    (ha : ℵ₀ < #A) (he : #A = #B) :
    ∃ e : A ≃+* B, ∀ r : R, e (algebraMap R A r) = algebraMap R B r := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R A
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R B
  have hR := mk_le_aleph0_iff.mpr (inferInstance : Countable R)
  have ha' := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hR ha
  have hb' := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht hR (ha.trans_eq he)
  obtain ⟨u⟩ := Cardinal.eq.mp (ha'.symm.trans (he.trans hb'))
  let f := hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R u).trans ht.1.aevalEquiv)
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let S := Algebra.adjoin R (Set.range ((↑) : s → A))
  let T := Algebra.adjoin R (Set.range ((↑) : t → B))
  refine ⟨IsAlgClosure.equivOfEquiv A B f.toRingEquiv,fun r => ?_⟩
  rw [IsScalarTower.algebraMap_apply R S A,IsScalarTower.algebraMap_apply R T B,
    IsAlgClosure.equivOfEquiv_algebraMap,show f.toRingEquiv (algebraMap R S r) =
      algebraMap R T r from f.commutes r]

private theorem faithful {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (h : Function.Injective (algebraMap R S)) : FaithfulSMul R S := by
  refine ⟨fun {a b} e => h ?_⟩
  simpa only [Algebra.smul_def,mul_one] using e 1

/-- Extend an embedding of a countable algebra of coefficients to an
automorphism of the ambient complex field over the algebraic numbers. -/
theorem extend (Ω : Subalgebra k ℂ) [Countable Ω] (f : Ω →ₐ[k] ℂ)
    (hf : Function.Injective f) : ∃ σ : ℂ ≃ₐ[k] ℂ, ∀ z : Ω, σ z = f z := by
  have h : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  let e₁ : Algebra Ω ℂ := inferInstance
  let e₂ : Algebra Ω ℂ := f.toRingHom.toAlgebra
  have h₁ : @FaithfulSMul Ω ℂ e₁.toSMul := inferInstance
  have h₂ : @FaithfulSMul Ω ℂ e₂.toSMul := @faithful Ω ℂ _ _ e₂ hf
  obtain ⟨σ,hσ⟩ := @match_embeddings Ω ℂ ℂ _ _ _ _ _ _ _ e₁ e₂ h₁ h₂ h rfl
  have hs (z : Ω) : σ z = f z := hσ z
  exact ⟨AlgEquiv.ofRingEquiv (f := σ) (fun z => (hs (algebraMap k Ω z)).trans
    (f.commutes z)),hs⟩

private theorem embed_tensor (K V W L : Type) [Field K] [IsAlgClosed K]
    [CommRing V] [IsDomain V] [Algebra K V] [Countable V]
    [CommRing W] [IsDomain W] [Algebra K W] [Countable W]
    [Field L] [IsAlgClosed L] [Uncountable L] [Algebra K L]
    [Algebra V L] [IsScalarTower K V L] [FaithfulSMul V L] :
    ∃ (f : W →ₐ[K] L) (e : W ⊗[K] V →ₐ[K] L), Function.Injective f ∧ Function.Injective e ∧
      (∀ a : W, e (a ⊗ₜ[K] 1) = f a) ∧ (∀ b : V, e (1 ⊗ₜ[K] b) = algebraMap V L b) := by
  letI : IsDomain (V ⊗[K] W) := IdealTransfer.tensor_domain
  letI : Countable (V ⊗[K] W) := CM.countable_tensor K V W
  have hi : Function.Injective (algebraMap V (V ⊗[K] W)) :=
    Algebra.TensorProduct.includeLeft_injective (R := K) (S := V) (A := V) (B := W)
      (algebraMap K W).injective
  letI : FaithfulSMul V (V ⊗[K] W) := faithful (R := V) (S := V ⊗[K] W) hi
  obtain ⟨f,hf⟩ := CM.embed_countable_extension V (V ⊗[K] W) L
  let g := (f.restrictScalars K).comp
    (Algebra.TensorProduct.includeRight : W →ₐ[K] V ⊗[K] W)
  have hg : Function.Injective g := hf.comp
    (Algebra.TensorProduct.includeRight_injective (R := K) (A := V) (B := W) (algebraMap K V).injective)
  let c := Algebra.TensorProduct.comm K W V
  refine ⟨g,(f.restrictScalars K).comp c.toAlgHom,hg,hf.comp c.injective,fun a => ?_,fun b => ?_⟩
  · change f ((Algebra.TensorProduct.comm K W V) (a ⊗ₜ[K] 1)) = _
    rw [Algebra.TensorProduct.comm_tmul]
    rfl
  · change f ((Algebra.TensorProduct.comm K W V) (1 ⊗ₜ[K] b)) = _
    rw [Algebra.TensorProduct.comm_tmul]
    exact f.commutes b

theorem separate (Ω : Subalgebra k ℂ) [Countable Ω] :
    ∃ (σ : ℂ ≃ₐ[k] ℂ) (e : Ω ⊗[k] P →ₐ[k] ℂ), Function.Injective e ∧
      (∀ a : Ω, e (a ⊗ₜ[k] 1) = σ a) ∧ (∀ b : P, e (1 ⊗ₜ[k] b) = (b:ℂ)) := by
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  letI : Uncountable ℂ := aleph0_lt_mk_iff.mp (by rw [mk_complex]; exact aleph0_lt_continuum)
  letI : Countable P := countable_P
  obtain ⟨f,e,hf,he,hl,hr⟩ := embed_tensor k P Ω ℂ
  obtain ⟨σ,hσ⟩ := extend Ω f hf
  exact ⟨σ,e,he,fun a => (hl a).trans (hσ a).symm,hr⟩

private local instance poly_countable {R J : Type*} [CommSemiring R]
    [Countable R] [Countable J] : Countable (MvPolynomial J R) :=
  (AddMonoidAlgebra.coeffEquiv (R := R) (M := J →₀ ℕ)).injective.countable

theorem countable_scalars (s : Set ℂ) (hs : s.Countable) :
    Countable (Algebra.adjoin k s) := by
  letI : Countable k := countable_k
  letI : Countable s := hs.to_subtype
  have h : Set.Countable (Algebra.adjoin k s : Set ℂ) := by
    rw [Algebra.adjoin_eq_range,AlgHom.coe_range]
    exact Set.countable_range _
  exact h.to_subtype

end OrbitCurve

namespace OrbitRead
open Polynomial
variable {I G : Type*} [Group G] (D : OrbitRead I G)

private theorem poly_ext {p q : ℂ[X]} (e : ∀ t : ℂˣ, p.eval (t : ℂ) = q.eval (t : ℂ)) : p = q := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))).mono ?_
  intro t ht
  exact e (Units.mk0 t ht.2)

theorem path (i : I) : ∃ H : P →ₐ[k] ℂ[X],
    (∀ a (t : ℂˣ), (H a).eval (t : ℂ) = D.φ (D.ν i t) a) ∧
    (∀ a, (H a).eval 1 = (a : ℂ)) ∧ H tau = C (tau : ℂ) * X := by
  have h (a : P) : ∃ p : ℂ[X], ∀ t : ℂˣ, p.eval (t : ℂ) = D.φ (D.ν i t) a := by
    simpa only [one_mul,mul_one] using D.poly a 1 1 i
  choose f hf using h
  let H : P →ₐ[k] ℂ[X] :=
    { toFun := f
      map_one' := poly_ext (fun t => by rw [hf,map_one,eval_one])
      map_zero' := poly_ext (fun t => by rw [hf,map_zero,eval_zero])
      map_add' := fun a b => poly_ext (fun t => by rw [hf,eval_add,hf,hf]; exact (D.φ _).map_add' _ _)
      map_mul' := fun a b => poly_ext (fun t => by rw [hf,eval_mul,hf,hf]; exact (D.φ _).map_mul' _ _)
      commutes' := fun c => poly_ext (fun t => by
        rw [hf,AlgHom.commutes,Polynomial.algebraMap_apply,eval_C]) }
  refine ⟨H,hf,fun a => ?_,poly_ext (fun t => ?_)⟩
  · change (f a).eval 1 = P.val a
    simpa only [Units.val_one,D.one,D.start] using hf a 1
  · have he := D.scale 1 1 i t
    rw [one_mul,mul_one,one_mul,D.start] at he
    change (f tau).eval _ = _
    rw [hf,he,eval_mul,eval_C,eval_X,mul_comm]
    rfl

private theorem localize_curve {K A Ω : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing Ω] [Algebra K Ω] {τ : A} (F : A →ₐ[K] Polynomial (Ω ⊗[K] A))
    (h1 : ∀ a, (F a).eval 1 = 1 ⊗ₜ[K] a) (hτ : F τ = C (1 ⊗ₜ[K] τ) * X) :
    Nonempty (Curve.LocalCurve K Ω τ) := by
  let r := Algebra.TensorProduct.map (AlgHom.id K Ω)
    (IsScalarTower.toAlgHom K A (Localization.Away τ))
  have hr (a : A) : r (1 ⊗ₜ[K] a) = j K Ω τ a := by
    unfold r
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  refine ⟨⟨(Polynomial.mapAlgHom r).comp F,fun a => ?_,?_⟩⟩
  · change eval 1 ((F a).map r.toRingHom) = _
    have he := eval_map_apply (p := F a) r.toRingHom 1
    rw [map_one,h1] at he
    exact he.trans (hr a)
  · change (F τ).map r.toRingHom = _
    rw [hτ,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
      show r.toRingHom _ = _ from hr τ]

private theorem lift_curve {K A Ω L : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing Ω] [Algebra K Ω] [Field L] [Algebra K L] {τ : A}
    (H : A →ₐ[K] Polynomial L) (e : Ω ⊗[K] A →ₐ[K] L) (he : Function.Injective e)
    (h1 : ∀ a, (H a).eval 1 = e (1 ⊗ₜ[K] a)) (hτ : H τ = C (e (1 ⊗ₜ[K] τ)) * X)
    {s : Set A} (hs : Algebra.adjoin K s = ⊤)
    (ev : ∀ a ∈ s, ∃ u : Set K, u.Infinite ∧ ∀ x ∈ u,
        (H a).eval (algebraMap K L x) ∈ Set.range e) :
    Nonempty (Curve.LocalCurve K Ω τ) := by
  obtain ⟨F,hF⟩ := lift_of_generator_evaluations H e he hs ev
  refine localize_curve F (fun a => he ?_) (Polynomial.map_injective e.toRingHom he ?_)
  · change e.toRingHom ((F a).eval 1) = e (1 ⊗ₜ[K] a)
    rw [← eval_map_apply,map_one,hF,h1]
  · rw [hF,hτ,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X]
    rfl

theorem curve_of_powers {Ω : Type} [CommRing Ω] [Algebra k Ω] (i : I)
    (e : Ω ⊗[k] P →ₐ[k] ℂ) (he : Function.Injective e)
    (hj : ∀ a : P, e (1 ⊗ₜ[k] a) = (a:ℂ))
    (hp : ∀ a : P, (a:ℂ) ∈ generators → ∀ n : ℕ, D.φ (D.ν i (twoUnit^n)) a ∈ Set.range e) :
    Nonempty (Curve.LocalCurve k Ω tau) := by
  obtain ⟨H,hH,h1,hτ⟩ := D.path i
  have ev (a : P) (ha : (a:ℂ) ∈ generators) :
      ∃ s : Set k, s.Infinite ∧ ∀ x ∈ s, (H a).eval (algebraMap k ℂ x) ∈ Set.range e := by
    have hi : Function.Injective (fun n : ℕ => (2:k)^n) := by
      intro u v hu
      apply Nat.pow_right_injective (a := 2) (by decide)
      apply Nat.cast_injective (R := k)
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using hu
    refine ⟨_,Set.infinite_range_of_injective hi,?_⟩
    rintro _ ⟨n,rfl⟩
    have h : algebraMap k ℂ ((2:k)^n) = ((twoUnit^n : ℂˣ) : ℂ) := by rw [map_pow,map_ofNat]; simp [twoUnit]
    rw [h,hH]
    exact hp a ha n
  have hs : Algebra.adjoin k {a : P | (a:ℂ) ∈ generators} = ⊤ :=
    Algebra.adjoin_adjoin_coe_preimage (s := generators)
  exact lift_curve (K := k) (A := P) (Ω := Ω) (L := ℂ) (τ := tau) H e he
    (fun a => (h1 a).trans (hj a).symm) (by rw [hj,hτ]) hs ev

end OrbitRead

namespace OrbitTables
open MvPolynomial
variable {I G : Type*} [Group G] {T : OrbitTables I G} (M : T.MatrixAction)

/-- Only generators need a table whose initial entries are effective. -/
def Effective (T : OrbitTables I G) : Prop :=
  ∀ a : P, (a:ℂ) ∈ generators → ∃ j, ∃ p : MvPolynomial (T.ι j) k,
    aeval (T.x j 1) p = (a : ℂ) ∧ ∀ u, T.x j 1 u ∈ P

/-- Every automorphism fixing the algebraic numbers occurs as the inverse
twist of a direction. Only the powers of 2 in that direction are used. -/
def MatrixAction.Twists : Prop :=
  ∀ σ : ℂ ≃ₐ[k] ℂ, ∃ i, (∀ z, σ (M.σ i z) = z) ∧
    ∀ n : ℕ, T.ν i (twoUnit^n) = (T.ν i twoUnit)^n

private theorem powers_mem (j : T.J) (i : I) (B : Subalgebra k ℂ)
    (hx : ∀ u, T.x j 1 u ∈ B) (hA : ∀ u v, M.A j i u v ∈ B)
    (n : ℕ) (u : T.ι j) : T.x j ((T.ν i twoUnit)^n) u ∈ B := by
  induction n generalizing u with
  | zero => rw [pow_zero]; exact hx u
  | succ n ih =>
    let g : words T.ν := ⟨_,(words T.ν).pow_mem (mem_words T.ν i twoUnit) n⟩
    rw [pow_succ']
    change T.x j (T.ν i twoUnit * g) u ∈ B
    rw [M.step j i g u]
    exact B.sum_mem (fun v _ => B.mul_mem (hA u v) (ih v))

private theorem poly_mem {ι : Type} (B : Subalgebra k ℂ) (p : MvPolynomial ι k)
    (x : ι → ℂ) (h : ∀ u, x u ∈ B) : aeval x p ∈ B := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact B.algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
  | mul_X p u hp => rw [map_mul,aeval_X]; exact B.mul_mem hp (h u)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- A single countable coefficient domain works for all generators and
all powers. No input of the form WeightedCover is used. -/
theorem MatrixAction.curve (tw : M.Twists) (eff : T.Effective) :
    ∃ Ω : Subalgebra k ℂ, Countable Ω ∧ Nonempty (Curve.LocalCurve k Ω tau) := by
  let A := {a : P // (a:ℂ) ∈ generators}
  letI : Countable P := countable_P
  have cap (a : A) := eff a.val a.property
  choose u p hp hx using cap
  let i₀ := T.dir Galois.inclusion
  let coeff (a : A) (v : T.ι (u a) × T.ι (u a)) := M.σ i₀ (M.A (u a) i₀ v.1 v.2)
  let s : Set ℂ := ⋃ a : A, Set.range (coeff a)
  have hs : s.Countable := Set.countable_iUnion (fun a => Set.countable_range (coeff a))
  let Ω := Algebra.adjoin k s
  letI : Countable Ω := OrbitCurve.countable_scalars s hs
  obtain ⟨σ,e,he,hσ,hb⟩ := OrbitCurve.separate Ω
  obtain ⟨i,hi,hpow⟩ := tw σ
  have hA (a : A) (v w : T.ι (u a)) : M.A (u a) i v w ∈ e.range := by
    have hz : coeff a (v,w) ∈ Ω := Algebra.subset_adjoin
      (Set.mem_iUnion.mpr ⟨a,(v,w),rfl⟩)
    refine ⟨(⟨_,hz⟩ : Ω) ⊗ₜ[k] 1,?_⟩
    refine (hσ ⟨_,hz⟩).trans ?_
    change σ (M.σ i₀ (M.A (u a) i₀ v w)) = _
    rw [M.constant _ i₀ i,hi]
  have hx' (a : A) (v : T.ι (u a)) : T.x (u a) 1 v ∈ e.range :=
    ⟨1 ⊗ₜ[k] (⟨_,hx a v⟩ : P),hb _⟩
  refine ⟨Ω,inferInstance,T.orbit.curve_of_powers i e he hb ?_⟩
  intro a ha n
  let b : A := ⟨a,ha⟩
  change T.F a (T.ν i (twoUnit ^ n)) ∈ e.range
  rw [T.read _ (p b) (hp b),hpow]
  exact poly_mem e.range _ _ (powers_mem M _ i e.range (hx' b) (hA b) n)

theorem MatrixAction.target [Group I] (tw : M.Twists) (eff : T.Effective)
    (H : T.Density) (R : T.orbit.PolarizedReadings) (C : T.orbit.Rotations)
    (q : MixedCoordinates) : Target := by
  obtain ⟨Ω,_,⟨U⟩⟩ := M.curve tw eff
  exact target_of_local_curve (T.weights M H R C) q U

end OrbitTables
end PeriodFactor.Numbers
