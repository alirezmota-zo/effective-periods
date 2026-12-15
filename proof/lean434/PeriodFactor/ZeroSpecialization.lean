import PeriodFactor.Primitive
import PeriodFactor.Ideal
import Mathlib.RingTheory.Flat.Basic

/-!
# Specialization at the zero Tate parameter

For every proper coordinate ideal containing the Tate variable, membership of
a constant in its extension is exactly divisibility by the Tate parameter.
Map the constants to the ambient quotient by the parameter, and the remaining
variables to the coordinate quotient. Over a field their tensor product still
detects every nonzero class of a constant.

A nonzero split into two nonunits therefore suffices for the failure of
primality. Neither a grading nor a classification of divisors is needed.
-/

noncomputable section
namespace PeriodFactor.Curve
open MvPolynomial
open scoped TensorProduct

variable {k A σ : Type*} [Field k] [CommRing A] [Algebra k A] {τ : A} {y : σ → A}

/-- Exact membership on the coefficient subring for any proper ideal of
the coordinate ring containing the distinguished variable. -/
theorem zero_contract (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ) (J : Ideal (Poly σ k)) (hJ : J ≠ ⊤) (h : X none ∈ J)
    {a : A} (ha : a ∈ T.base) :
    a ∈ J.map (present k τ y).toRingHom ↔ τ ∣ a := by
  let I := Ideal.span ({τ} : Set A)
  let B := A ⧸ I
  let D := Poly σ k ⧸ J
  haveI : Nontrivial D := Ideal.Quotient.nontrivial_iff.mpr hJ
  let ι : B →ₐ[k] B ⊗[k] D := Algebra.TensorProduct.includeLeft
  let η : D →ₐ[k] B ⊗[k] D := Algebra.TensorProduct.includeRight
  let L := ι.comp (Ideal.Quotient.mkₐ k I)
  let U := η.comp (Ideal.Quotient.mkₐ k J)
  have hL : L τ = 0 := by
    change ι (Ideal.Quotient.mk I τ) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton τ)),map_zero]
  have hU (p : Poly σ k) (hp : p ∈ J) : U p = 0 := by
    change η (Ideal.Quotient.mk J p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]
  let F := (eval₂Hom (L.toRingHom.comp T.base.subtype)
    (fun i => U (X (some i)))).comp T.encode
  have hbase (z : A) (hz : z ∈ T.base) : F z = L z := by
    have e : T.encode z = C (⟨z,hz⟩ : T.base) := T.encode_base ⟨z,hz⟩
    rw [show F z = _ from RingHom.comp_apply _ _ z,e,eval₂Hom_C]
    rfl
  have he : F.comp (present k τ y).toRingHom = U.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change F (aeval (coords τ y) (C c : Poly σ k)) = U (C c)
      rw [aeval_C,hbase _ (T.mem_base_of_fixed (hs c)),L.commutes]
      exact (U.commutes c).symm
    · intro i
      change F (present k τ y (X i)) = U (X i)
      cases i with
      | none => rw [present_none,hbase _ (T.mem_base_of_fixed ht),hL,hU _ h]
      | some i => rw [present_some]; simp [F]
  have hk : J.map (present k τ y).toRingHom ≤ RingHom.ker F := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change F.comp (present k τ y).toRingHom p = 0
    rw [he]
    exact hU p hp
  constructor
  · intro hm
    have hz := RingHom.mem_ker.mp (hk hm)
    rw [hbase _ ha] at hz
    have hi : Function.Injective ι :=
      Algebra.TensorProduct.includeLeft_injective (algebraMap k D).injective
    have hh : Ideal.Quotient.mk I a = 0 := hi (hz.trans (map_zero ι).symm)
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh)
  · rintro ⟨b,rfl⟩
    have hm : τ ∈ J.map (present k τ y).toRingHom := by
      have hh := Ideal.mem_map_of_mem (present k τ y).toRingHom h
      change present k τ y (X none) ∈ _ at hh
      rwa [present_none] at hh
    exact Ideal.mul_mem_right _ _ hm

variable [IsDomain A]

/-- Both factors of a nonzero product that is constant in the split
polynomial coordinates belong to the coefficient subring. -/
theorem constant_split (T : Transport y) (ht : T.rev τ = C τ) (h0 : τ ≠ 0)
    {x z : A} (he : τ = x*z) : x ∈ T.base ∧ z ∈ T.base := by
  let t : T.base := ⟨τ,T.mem_base_of_fixed ht⟩
  have hn : t ≠ 0 := fun h => h0 (congrArg Subtype.val h)
  have hh : T.encode x * T.encode z = C t := by
    rw [← map_mul,← he]
    exact T.encode_base t
  have aux (a : A) (ha : T.encode a = C (eval 0 (T.encode a))) : a ∈ T.base := by
    have h := congrArg T.decode ha
    rw [T.decode_encode,T.decode_C] at h
    exact h ▸ (eval 0 (T.encode a)).property
  obtain ⟨hx,hz⟩ := Detection.constant_factors hn hh
  exact ⟨aux _ hx,aux _ hz⟩

/-- Here the ideal only needs to be proper and the two factors only need
to be nonunits. -/
theorem zero_of_split (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ) (h0 : τ ≠ 0) {x z : A} (he : τ = x*z)
    (hx : ¬ IsUnit x) (hz : ¬ IsUnit z) (J : Ideal (Poly σ k)) (hJ : J ≠ ⊤)
    (h : X none ∈ J) : ¬ (J.map (present k τ y).toRingHom).IsPrime := by
  obtain ⟨hxb,hzb⟩ := constant_split T ht h0 he
  have hτ : τ ∈ J.map (present k τ y).toRingHom :=
    (zero_contract T hs ht J hJ h (T.mem_base_of_fixed ht)).mpr dvd_rfl
  have hne : x*z ≠ 0 := he ▸ h0
  have aux {a b : A} (e : τ = a*b) (ha : a ≠ 0) (hb : ¬ IsUnit b)
      (hd : τ ∣ a) : False := by
    obtain ⟨u,hu⟩ := hd
    rw [e,mul_assoc] at hu
    exact hb (IsUnit.of_mul_eq_one u (mul_left_cancel₀ ha (hu.symm.trans (mul_one a).symm)))
  intro hp
  have hmul : x*z ∈ J.map (present k τ y).toRingHom := by rw [← he]; exact hτ
  rcases hp.mem_or_mem hmul with hu|hu
  · exact aux he (left_ne_zero_of_mul hne) hz ((zero_contract T hs ht J hJ h hxb).mp hu)
  · exact aux (he.trans (mul_comm x z)) (right_ne_zero_of_mul hne) hx
      ((zero_contract T hs ht J hJ h hzb).mp hu)

theorem zero_specialization (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ) (h0 : τ ≠ 0)
    (split : ∃ x z, τ = x*z ∧ Irreducible x ∧ Irreducible z)
    (J : Ideal (Poly σ k)) (hJ : J.IsPrime) (h : X none ∈ J) :
    ¬ (J.map (present k τ y).toRingHom).IsPrime := by
  obtain ⟨x,z,he,hx,hz⟩ := split
  exact zero_of_split T hs ht h0 he hx.not_isUnit hz.not_isUnit J hJ.ne_top h

end PeriodFactor.Curve
