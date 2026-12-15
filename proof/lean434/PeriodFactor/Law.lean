import PeriodFactor.Ambient
import PeriodFactor.Decompose
import PeriodFactor.Length
import PeriodFactor.Relative
import PeriodFactor.Torus
import PeriodFactor.Uniqueness
import PeriodFactor.Algebra

/-!
# The factorization theorem relative to geometric input

No assertion of the existence of the geometric data is made here. In particular
the hypothesis on the coefficient tests concerns the whole ambient ring.
The polynomial coordinates include a distinguished variable at index none.
-/
noncomputable section
namespace PeriodFactor
open MvPolynomial
open scoped TensorProduct

variable {A k σ Γ : Type*} [CommRing A] [IsDomain A] [Field k] [Algebra k A]
    {τ : A} [Nonempty Γ]

def CM.System.toDegree (S : CM.System τ Γ) : TateDegree τ where
  degree := S.degree
  tate := S.degree_tate
  mul h := S.degree_mul h
  atom h := (S.irreducible_iff h).mp

/-- The complete list of possible divisors, existence of a factorization,
its length and the shapes of its two parts. Products are taken up to units. -/
structure FactorLaw (S : CM.System τ Γ) (a : A) (m : ℕ) (ps : List A) : Prop where
  source : Associated a (τ ^ m * ps.prod)
  retained : ∀ p ∈ ps, Prime p
  divisors : ∀ b : A, b ∣ a ↔
    ∃ (xs ys : List A) (w : ℕ) (n : Γ → ℕ), (xs ++ ys).Perm ps ∧
      S.ok n ∧ CM.Weight S.c w n ∧ (∀ x, n x ≤ m) ∧ Associated b (S.μ n * xs.prod)
  exists_factors : ∃ qs : List A, Associated qs.prod a ∧
      (∀ q ∈ qs, Irreducible q) ∧ qs.length = ps.length + 2 * m
  length : ∀ qs : List A, (∀ q ∈ qs, Irreducible q) → Associated qs.prod a →
    qs.length = ps.length + 2 * m
  shape : ∀ qs : List A, (∀ q ∈ qs, Irreducible q) → Associated qs.prod a →
    ∃ xs ys : List A, qs.Perm (xs ++ ys) ∧ List.Forall₂ Associated ps xs ∧
      Associated ys.prod (τ ^ m) ∧ ys.length = 2 * m ∧
      ∀ y ∈ ys, ∃ n, S.ok n ∧ CM.Weight S.c 1 n ∧ Associated y (S.μ n)

theorem CM.System.factorLaw (S : CM.System τ Γ) {a : A} {m : ℕ} {ps : List A}
    (hp : ∀ p ∈ ps, Prime p) (he : Associated a (τ ^ m * ps.prod)) :
    FactorLaw S a m ps := by
  refine ⟨he, hp, fun b => S.ambient_dvd_associated b a m ps hp he, ?_, ?_, ?_⟩
  · obtain ⟨qs,hqs,hi,hlen⟩ := tate_factorization_exists S.split_tate m ps hp
    exact ⟨qs,(Associated.of_eq hqs).trans he.symm,hi,hlen⟩
  · exact fun qs hi eq => S.toDegree.factor_length m ps hp qs hi (eq.trans he)
  · intro qs hi eq
    obtain ⟨xs,ys,perm,matchp,prod,len,ht⟩ :=
      S.toDegree.factor_shape m ps hp qs hi (eq.trans he)
    exact ⟨xs,ys,perm,matchp,prod,len,fun y hy =>
      (S.irr_type_iff (ht y hy).2.1).mp (ht y hy).1⟩

abbrev Poly (σ k : Type*) [Field k] := MvPolynomial (Option σ) k
def coords (τ : A) (y : σ → A) : Option σ → A := fun i => i.elim τ y
def present (k : Type*) [Field k] [Algebra k A] (τ : A) (y : σ → A) : Poly σ k →ₐ[k] A :=
  aeval (coords τ y)

omit [IsDomain A] in
@[simp] theorem present_none (y : σ → A) :
    present k τ y (X none) = τ := aeval_X _ _
omit [IsDomain A] in
@[simp] theorem present_some (y : σ → A) (i : σ) :
    present k τ y (X (some i)) = y i := aeval_X _ _

/-- Conclusions in the full ambient domain, including every prime ideal of
the polynomial subring and every nonzero polynomial in its generators. -/
structure ExtensionLaw (k : Type*) [Field k] [Algebra k A]
    (S : CM.System τ Γ) (y : σ → A) : Prop where
  polynomial : ∃ R : Subalgebra k A, τ ∈ R ∧
    ∃ e : MvPolynomial σ R ≃ₐ[k] A, ∀ i, e (X i) = y i
  independent : Function.Injective (present k τ y)
  transfer : ∀ J : Ideal (Poly σ k), J.IsPrime →
    ((J.map (present k τ y).toRingHom).IsPrime ↔ X none ∉ J)
  survives : ∀ p : Poly σ k, Irreducible p → ¬ Associated p (X none) →
    Prime (present k τ y p)
  law : ∀ f : Poly σ k, f ≠ 0 →
    ∃ (u : k) (m : ℕ) (ps : List (Poly σ k)), u ≠ 0 ∧
      f = C u * X none ^ m * ps.prod ∧
      (∀ p ∈ ps, Prime p ∧ ¬ Associated p (X none)) ∧
      (X none ^ m ∣ f ∧ ¬ X none ^ (m+1) ∣ f) ∧
      FactorLaw S (present k τ y f) m (ps.map (present k τ y))

variable {y : σ → A} {S : CM.System τ Γ}

omit [IsDomain A] [Nonempty Γ] in
theorem ExtensionLaw.coord_prime (h : ExtensionLaw k S y) (i : σ) : Prime (y i) := by
  rw [← present_some (k := k) (τ := τ) y i]
  apply h.survives _ X_prime.irreducible
  intro ha
  have hne : (some i : Option σ) = none := (MvPolynomial.X_dvd_X (R := k)).mp ha.dvd
  cases hne

variable {D ι : Type*} [CommRing D] [IsDomain D] [Algebra k D]

/-- Polynomial transport and scaled expansion suffice. The degree and CM
divisor information is used only on the distinguished fibre. -/
theorem extensionLaw [IsAlgClosed k] (S : CM.System τ Γ) (T : Transport y)
    (hs : ∀ c : k, T.rev (algebraMap k A c) = C (algebraMap k A c))
    (ht : T.rev τ = C τ)
    (H : Scaling k D ι (present k τ y).toRingHom (X none)) :
    ExtensionLaw k S y := by
  refine ⟨⟨T.coeffs hs, T.mem_base_of_fixed ht, T.algSplit hs, T.algSplit_X hs⟩,
    H.injective, H.prime_iff, ?_, ?_⟩
  · intro p hp hn
    exact H.prime_element X_prime.irreducible
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp) hn
  · intro f hf
    obtain ⟨u,m,ps,hu,he,hps⟩ := decompose_mvPolynomial (X none) hf
    have hu' := (isUnit_iff_ne_zero.mpr hu).map (C : k →+* Poly σ k)
    have he' : Associated f (X none ^ m * ps.prod) := by
      rw [he, mul_assoc]
      exact associated_unit_mul_left _ _ hu'
    refine ⟨u,m,ps,hu,he,hps,extracted_exponent X_prime.irreducible he' hps,
      S.factorLaw ?_ ?_⟩
    · intro r hr
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      exact H.prime_element X_prime.irreducible (hps p hp).1 (hps p hp).2
    · simpa only [map_mul,map_pow,present_none,map_list_prod] using he'.map (present k τ y)

end PeriodFactor
