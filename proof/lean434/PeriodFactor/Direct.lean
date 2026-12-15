import PeriodFactor.Primitive
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Direct detection by a grading vanishing on the chosen type

Each of the two complementary factors has weight zero at some index. Use a
different grading for each factor. Upon passing to a coefficient field and
rescaling the grading parameter, the selected factor maps to a nonzero
constant and the Tate element maps to the variable indexed by none. The
polynomial splitting supplies all remaining variables. This construction
needs no freeness over the Tate line.
-/
noncomputable section
namespace PeriodFactor.Detection
open MvPolynomial
variable {A k σ Γ D I : Type*} [CommRing A] [IsDomain A] [Field k] [Algebra k A]
    [CommRing D] [IsDomain D] {τ : A} [Nonempty Γ] {y : σ → A}

private theorem linear_test {L : Type*} [Field L] [Algebra k L] {z : L} (hz : z ≠ 0) :
    ∃ f : L →ₗ[k] k, f z = 1 := by
  let b := Module.Free.chooseBasis k L
  have h : b.repr z ≠ 0 := fun he => hz (b.repr.injective (he.trans (map_zero _).symm))
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp h
  have hn : b.coord i z ≠ 0 := hi
  exact ⟨(b.coord i z)⁻¹ • b.coord i, by
    rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hn]⟩

omit [IsDomain A] [Algebra k A] in
/-- A nonzero scalar image in a polynomial algebra over an extension field
gives a linear detector in the original polynomial algebra. -/
theorem over_field {L : Type*} [Field L] [Algebra k L] {x : A} {z : L}
    (φ : MvPolynomial σ k →+* A) (q : A →+* MvPolynomial σ L)
    (comp : ∀ p, q (φ p) = map (algebraMap k L) p) (hx : q x = C z) (hz : z ≠ 0) :
    Detected φ x := by
  obtain ⟨f,hf⟩ := linear_test (k := k) hz
  refine ⟨(extend f).comp q.toAddMonoidHom,?_,?_⟩
  · change extend f (q x) = 1
    rw [hx,extend_C,hf,map_one]
  · intro r a
    change extend f (q (φ r * a)) = r * extend f (q a)
    rw [map_mul,comp,extend_mul]

omit [IsDomain A] in
/-- Restore the y variables after prescribing a normalized Tate grading on
the coefficient ring. The test map need only be additive after projection. -/
theorem from_grading (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ)
    {L : Type*} [Field L] [Algebra k L]
    (q : A →+* MvPolynomial (Option σ) L)
    (hq : ∀ c : k, q (algebraMap k A c) = C (algebraMap k L c))
    (hτ : q τ = X none)
    {x : A} (hx : x ∈ T.base) {z : L} (he : q x = C z) (hz : z ≠ 0) :
    Detected (present k τ y).toRingHom x := by
  let Q := (eval₂Hom (q.comp T.base.subtype) (fun i => X (some i))).comp T.encode
  have hbase (a : A) (ha : a ∈ T.base) : Q a = q a := by
    have h : T.encode a = C (⟨a,ha⟩ : T.base) := T.encode_base ⟨a,ha⟩
    rw [show Q a = _ from RingHom.comp_apply _ _ a,h,eval₂Hom_C]
    rfl
  have h : Q.comp (present k τ y).toRingHom = map (algebraMap k L) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change Q (aeval (coords τ y) (C c : Poly σ k)) = _
      rw [aeval_C,hbase _ (T.mem_base_of_fixed (hs c)),hq,map_C]
    · intro i
      change Q (present k τ y (X i)) = _
      cases i with
      | none => rw [present_none,hbase _ (T.mem_base_of_fixed ht),hτ,map_X]
      | some i => rw [present_some,map_X]; simp [Q]
  exact over_field _ Q (fun p => DFunLike.congr_fun h p) ((hbase x hx).trans he) hz

/-- The chosen factor is fixed by at least one grading. -/
theorem zero_index (F : CM.Torus k D I Γ τ) {x : A}
    (hd : x ∣ τ) (hi : Irreducible x) :
    ∃ u : Γ, F.T u x = Polynomial.C (F.ι x) := by
  have h : x ∣ τ ^ 1 := by simpa using hd
  obtain ⟨n,hn,hw,hx⟩ := (F.system.irr_type_iff h).mp hi
  obtain ⟨v⟩ := ‹Nonempty Γ›
  have he := hw v
  obtain ⟨u,hu⟩ : ∃ u, n u = 0 := by
    by_cases hv : n v = 0
    · exact ⟨v,hv⟩
    · exact ⟨F.system.c v,by omega⟩
  exact ⟨u,by rw [F.scale_assoc hn hw hx u,hu,Polynomial.monomial_zero_left]⟩

/-- The orbit parameter is divided by the nonzero image of τ. -/
theorem torus_detector (F : CM.Torus k D I Γ τ) (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ)
    {x : A} (hd : x ∣ τ) (hi : Irreducible x) :
    Detected (present k τ y).toRingHom x := by
  obtain ⟨u,hu⟩ := zero_index F hd hi
  have hx : x ∈ T.base := by
    obtain ⟨z,hz⟩ := hd
    let t : T.base := ⟨τ,T.mem_base_of_fixed ht⟩
    have htz : t ≠ 0 := fun h => F.tau_ne_zero (congrArg Subtype.val h)
    have h : T.encode x * T.encode z = C t := by
      rw [← map_mul,← hz]
      exact T.encode_base t
    have he := (constant_factors htz h).1
    have he' := congrArg T.decode he
    rw [T.decode_encode,T.decode_C] at he'
    exact he' ▸ (eval 0 (T.encode x)).property
  let j := algebraMap D (FractionRing D)
  let g := j.comp F.ι
  letI : Algebra k (FractionRing D) := (g.comp (algebraMap k A)).toAlgebra
  have hg : Function.Injective g := (IsFractionRing.injective D (FractionRing D)).comp F.embedding
  have ht0 := (map_ne_zero_iff _ hg).mpr F.tau_ne_zero
  have hx0 := (map_ne_zero_iff _ hg).mpr hi.ne_zero
  let q : A →+* MvPolynomial (Option σ) (FractionRing D) :=
    (Polynomial.eval₂RingHom (C.comp j) (C (g τ)⁻¹ * X none)).comp (F.T u)
  have hq (a : A) (ha : F.T u a = Polynomial.C (F.ι a)) : q a = C (g a) := by
    simp only [q,RingHom.comp_apply,ha,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,g]
  have hc (c : k) : q (algebraMap k A c) = C (algebraMap k (FractionRing D) c) := by
    change q (algebraMap k A c) = C (g (algebraMap k A c))
    apply hq
    by_cases h : c = 0
    · simp [h]
    exact F.unit_constant _ ((isUnit_iff_ne_zero.mpr h).map (algebraMap k A))
  have hτ : q τ = X none := by
    rw [show q τ = _ from RingHom.comp_apply _ _ τ,
      F.scale_assoc (F.const_ok 1) (w := 2) (fun _ => rfl) F.tate u,
      Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,pow_one]
    change C (g τ) * (C (g τ)⁻¹ * X none) = _
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ ht0,map_one,one_mul]
  exact from_grading T hs ht q hc hτ hx (hq x hu) hx0

/-- Both coefficient tests follow directly from the two polynomial actions. -/
theorem direct_split (F : CM.Torus k D I Γ τ) (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ) :
    ∃ x z, x * z = (present k τ y).toRingHom (X none) ∧
      Detected (present k τ y).toRingHom x ∧ Detected (present k τ y).toRingHom z := by
  obtain ⟨x,z,hxz,hx,hz⟩ := F.system.split_tate
  exact ⟨x,z,hxz.symm.trans (present_none y).symm,
    torus_detector F T hs ht ⟨z,hxz⟩ hx,
    torus_detector F T hs ht ⟨x,hxz.trans (mul_comm _ _)⟩ hz⟩

end PeriodFactor.Detection
