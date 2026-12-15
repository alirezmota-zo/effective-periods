import PeriodFactor.Law
import PeriodFactor.Logarithms
import PeriodFactor.Double
import PeriodFactor.Analytic

/-!
# Application to the integral-defined subalgebra of ℂ

The statements in this file are implications. Their inputs concern operations
on actual numbers. They are neither declarations of new axioms nor evidence
that those operations exist. See Numbers, Double and Analytic for unconditional
statements about the same numerical elements.
-/
noncomputable section

namespace PeriodFactor.Numbers
open MvPolynomial

local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ

variable {σ Γ D E ι I : Type} [Nonempty Γ]
  [CommRing D] [IsDomain D] [Algebra k D] [CommRing E] [IsDomain E]

/-- A numerical presentation for a specified algebra of complex numbers.
The last requirement identifies the image without postulating injectivity. -/
structure Chart (B : Subalgebra k ℂ) (σ D ι : Type) [CommRing D] [Algebra k D] where
  y : σ → P
  T : Transport y
  fixed : ∀ c : k, T.rev (algebraMap k P c) = C (algebraMap k P c)
  fixed_tau : T.rev tau = C tau
  scaling : Scaling k D ι (present k tau y).toRingHom (X none)
  image_eq : (P.val.comp (present k tau y)).range = B

/-- With the hypotheses displayed, this is the factorization conclusion for
the given complex algebra B in the actual effective numerical period ring. -/
structure NumericalLaw (B : Subalgebra k ℂ) (G : CM.System tau Γ) (y : σ → P) : Prop where
  inside : B ≤ P
  polynomial : ∃ e : Poly σ k ≃ₐ[k] B, ∀ p, (e p : ℂ) = (present k tau y p : ℂ)
  extension : ExtensionLaw k G y
  units : ∀ a : P, IsUnit a ↔ ∃ u : kˣ, a = algebraMap k P ↑u
  tate_divisors : ∀ (m : ℕ) (a : P), a ∣ tau^m ↔
    ∃ (w : ℕ) (n : Γ → ℕ) (u : kˣ), G.ok n ∧ CM.Weight G.c w n ∧
      (∀ x, n x ≤ m) ∧ a = algebraMap k P ↑u * G.μ n
  all_elements : ∀ a : P, (a : ℂ) ∈ B → a ≠ 0 →
    ∃ (m : ℕ) (ps : List P), FactorLaw G a m ps

variable {B : Subalgebra k ℂ}

/-- Reduction with no factorization, independence or prime-ideal assumption.
A chart and actions on P still have to be constructed. -/
theorem numerical_of_actions (C₀ : Chart B σ D ι) (F : CM.Torus k E I Γ tau) :
    NumericalLaw B F.system C₀.y := by
  have H := extensionLaw F.system C₀.T C₀.fixed C₀.fixed_tau C₀.scaling
  let φ := present k tau C₀.y
  have hi : Function.Injective (P.val.comp φ) := fun _ _ h => H.independent (Subtype.ext h)
  refine ⟨?_,?_,H,fun _ => F.units_iff,fun _ _ => F.classify,?_⟩
  · rw [← C₀.image_eq]
    rintro _ ⟨p,rfl⟩
    exact (φ p).property
  · have aux : ∀ (T : Subalgebra k ℂ), (P.val.comp φ).range = T →
        ∃ e : Poly σ k ≃ₐ[k] T, ∀ p, (e p : ℂ) = (φ p : ℂ) := by
      rintro _ rfl
      exact ⟨AlgEquiv.ofInjective _ hi,fun _ => rfl⟩
    exact aux B C₀.image_eq
  · intro a ha hn
    rw [← C₀.image_eq] at ha
    obtain ⟨f,hf⟩ := ha
    have he : φ f = a := Subtype.ext hf
    have hne : f ≠ 0 := by
      intro h
      apply hn
      rw [← he,h,map_zero]
    obtain ⟨_,m,ps,_,_,_,_,h⟩ := H.law f hne
    rw [← he]
    exact ⟨m,ps.map φ,h⟩

/-- The precise assertion of the 22-factor example. It uses complex zeta and
the real circle constant, with no variables in place of those numbers. -/
def TwentyTwo : Prop :=
  (∃ qs : List P, qs.prod = tau ^ 10 * zetaThree ^ 2 ∧
    (∀ q ∈ qs, Irreducible q) ∧ qs.length = 22) ∧
  ∀ qs : List P, Associated qs.prod (tau ^ 10 * zetaThree ^ 2) →
    (∀ q ∈ qs, Irreducible q) → qs.length = 22 ∧
    ∃ xs ys : List P, qs.Perm (xs ++ ys) ∧
      List.Forall₂ Associated [zetaThree,zetaThree] xs ∧
      Associated ys.prod (tau ^ 10) ∧ ys.length = 20 ∧
      ∀ y ∈ ys, Irreducible y ∧ y ∣ tau ^ 10

/-- A weaker sufficient input than an action on all multiple zeta values. -/
theorem twentyTwo_of_degree (d : TateDegree tau)
    (hs : ∃ a b, tau = a * b ∧ Irreducible a ∧ Irreducible b)
    (hp : Prime zetaThree) : TwentyTwo := by
  have hl : ∀ p ∈ [zetaThree,zetaThree], Prime p := by simp [hp]
  have eq : [zetaThree,zetaThree].prod = zetaThree ^ 2 := by simp [pow_two]
  constructor
  · obtain ⟨qs,he,hi,hn⟩ := tate_factorization_exists hs 10 _ hl
    rw [eq] at he
    exact ⟨qs,he,hi,hn⟩
  · intro qs he hi
    rw [← eq] at he
    obtain ⟨xs,ys,hq,hx,hy,hlen,hys⟩ := d.factor_shape 10 _ hl qs hi he
    exact ⟨d.factor_length 10 _ hl qs hi he, xs,ys,hq,hx,hy,hlen,
      fun y h => ⟨(hys y h).1,(hys y h).2.1⟩⟩

/-- Three names for the numerical coordinates, independent of order convention. -/
def Named (y : σ → P) : Prop :=
  zetaThree ∈ Set.range y ∧ zeta35 ∈ Set.range y ∧ logTwo ∈ Set.range y

/-- This test only needs transport and the CM actions. It does not use the
coefficient or prime-ideal tests in Scaling, or assume any of the three primes. -/
theorem named_of_actions {y : σ → P} (T : Transport y) (hn : Named y)
    (F : CM.Torus k E I Γ tau) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo ∧ TwentyTwo := by
  have hp : ∀ a ∈ Set.range y, Prime a := by
    rintro _ ⟨i,rfl⟩
    exact T.prime_coord i
  exact ⟨hp _ hn.1, hp _ hn.2.1, hp _ hn.2.2,
    twentyTwo_of_degree F.system.toDegree F.system.split_tate (hp _ hn.1)⟩

/-- Unconditional existence of a 22-term product in P. The additional claim
that the displayed terms are irreducible does not occur here. -/
theorem exhibited_twentyTwo {q : ℚ} (hq : 0 < q) (hu : q < 1/2) :
    let a := Analytic.leftP q hq hu
    let b := Analytic.rightP q hq hu
    let qs := List.replicate 10 a ++ List.replicate 10 b ++ [zetaThree,zetaThree]
    qs.prod = tau ^ 10 * zetaThree ^ 2 ∧ qs.length = 22 := by
  simp only [List.prod_append,List.prod_replicate,List.prod_cons,List.prod_nil,mul_one,
    ← mul_pow,Analytic.complementary_periods,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil,pow_two]
  exact ⟨trivial,trivial⟩

end PeriodFactor.Numbers
