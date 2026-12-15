import PeriodFactor.Split

/-! Exact descent criterion for a chosen pair of transformations.
Here π may be evaluation of formal symbols as numbers. Its injectivity is not assumed. -/

namespace PeriodFactor
open MvPolynomial
noncomputable section
variable {A B C₀ ι : Type*} [CommRing A] [CommRing B] [CommRing C₀]
  (π : A →+* B) (onto : Function.Surjective π)

namespace Descent
variable (g : A →+* C₀) (h : ∀ a, π a = 0 → g a = 0)

include h in
theorem respects {a b : A} (he : π a = π b) : g a = g b :=
  sub_eq_zero.mp (by rw [← map_sub]; exact h _ (by rw [map_sub, he, sub_self]))

def push (onto : Function.Surjective π) (h : ∀ a, π a = 0 → g a = 0) : B →+* C₀ where
  toFun b := g (Function.surjInv onto b)
  map_one' := by
    rw [← map_one g]
    exact respects π g h (by rw [Function.surjInv_eq onto, map_one])
  map_zero' := by
    rw [← map_zero g]
    exact respects π g h (by rw [Function.surjInv_eq onto, map_zero])
  map_mul' a b := by
    rw [← map_mul]
    exact respects π g h (by simp only [map_mul, Function.surjInv_eq])
  map_add' a b := by
    rw [← map_add]
    exact respects π g h (by simp only [map_add, Function.surjInv_eq])

theorem push_apply (a : A) : push π g onto h (π a) = g a :=
  respects π g h (Function.surjInv_eq onto _)

end Descent
namespace Transport
variable {y : ι → A} (T : Transport y)

/-- The forward and reverse substitutions preserve the relations killed by π. -/
def Stable (π : A →+* B) (T : Transport y) : Prop :=
  (∀ a, π a = 0 → MvPolynomial.map π (T.fwd a) = 0) ∧
  (∀ a, π a = 0 → MvPolynomial.map π (T.rev a) = 0)

private theorem change_coeff (r : A →+* MvPolynomial ι A) (s : B →+* MvPolynomial ι B)
    (h : ∀ a, s (π a) = MvPolynomial.map π (r a)) (p : MvPolynomial ι A) :
    eval₂Hom s X (MvPolynomial.map π p) = MvPolynomial.map π (eval₂Hom r X p) := by
  have e : (eval₂Hom s X).comp (MvPolynomial.map π) =
      (MvPolynomial.map π).comp (eval₂Hom r X) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, map_C, eval₂Hom_C, h]
    · intro i
      simp only [RingHom.comp_apply, map_X, eval₂Hom_X']
  exact DFunLike.congr_fun e p

include onto in
theorem descends_iff :
    Stable π T ↔ ∃ U : Transport (π ∘ y),
      (∀ a, U.fwd (π a) = MvPolynomial.map π (T.fwd a)) ∧
      (∀ a, U.rev (π a) = MvPolynomial.map π (T.rev a)) := by
  constructor
  · intro h
    let f := Descent.push π ((MvPolynomial.map π).comp T.fwd) onto h.1
    let r := Descent.push π ((MvPolynomial.map π).comp T.rev) onto h.2
    have hf : ∀ a, f (π a) = MvPolynomial.map π (T.fwd a) := Descent.push_apply _ _ _ _
    have hr : ∀ a, r (π a) = MvPolynomial.map π (T.rev a) := Descent.push_apply _ _ _ _
    refine ⟨⟨f, r, ?_, ?_, ?_, ?_⟩, hf, hr⟩
    · intro i
      simp only [Function.comp_apply, hf, T.shift, map_add, map_C, map_X]
    · intro i
      simp only [Function.comp_apply, hr, T.unshift, map_sub, map_C, map_X]
    · intro b
      obtain ⟨a, rfl⟩ := onto b
      rw [hf, change_coeff π T.rev r hr, T.cancel₁, map_C]
    · intro b
      obtain ⟨a, rfl⟩ := onto b
      rw [hr, change_coeff π T.fwd f hf, T.cancel₂, map_C]
  · rintro ⟨U,hf,hr⟩
    exact ⟨fun a ha => by rw [← hf, ha, map_zero], fun a ha => by rw [← hr, ha, map_zero]⟩

include onto in
theorem prime_of_stable [IsDomain B] (h : Stable π T) (i : ι) : Prime (π (y i)) := by
  obtain ⟨U, _, _⟩ := (descends_iff π onto T).mp h
  exact U.prime_coord i
end Transport
end
end PeriodFactor
