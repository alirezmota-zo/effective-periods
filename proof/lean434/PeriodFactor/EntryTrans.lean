import PeriodFactor.Displacement
import Mathlib.RingTheory.Algebraic.Defs

/-!
# Transcendence from a moving entry

A tuple may vary through arbitrary points of its polynomial locus.
If the entries in a selected set stay fixed, every polynomial relation
over their generated algebra specializes to the same univariate polynomial.
An entry taking infinitely many values therefore has no nonzero relation.
-/

namespace PeriodFactor.FiniteMotion
open MvPolynomial

theorem entry_transcendental {k K ι : Type*} [Field k] [Field K] [Algebra k K]
    {b : ι → K} (s : Set ι) (j : ι) (v : ℕ → ι → K)
    (h : ∀ n, ∀ p : MvPolynomial ι k, aeval b p = 0 → aeval (v n) p = 0)
    (hs : ∀ n, ∀ l ∈ s, v n l = b l) (hi : Function.Injective (fun n => v n j)) :
    Transcendental (Algebra.adjoin k (b '' s)) (b j) := by
  let A := Algebra.adjoin k (b '' s)
  have coeff (x : K) (hx : x ∈ Algebra.adjoin k (b '' s)) :
      ∃ p : MvPolynomial ι k, aeval b p = x ∧ ∀ n, aeval (v n) p = x := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l,hl,rfl⟩ := hx
      exact ⟨X l,aeval_X _ _,fun n => (aeval_X _ _).trans (hs n l hl)⟩
    | algebraMap c => exact ⟨C c,aeval_C _ _,fun n => aeval_C _ _⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨p,hp,ep⟩ := hx
      obtain ⟨q,hq,eq⟩ := hy
      exact ⟨p+q,by rw [map_add,hp,hq],fun n => by rw [map_add,ep,eq]⟩
    | mul _ _ _ _ hx hy =>
      obtain ⟨p,hp,ep⟩ := hx
      obtain ⟨q,hq,eq⟩ := hy
      exact ⟨p*q,by rw [map_mul,hp,hq],fun n => by rw [map_mul,ep,eq]⟩
  have lift (q : Polynomial A) : ∃ p : MvPolynomial ι k,
      aeval b p = Polynomial.aeval (b j) q ∧
      ∀ n, aeval (v n) p = Polynomial.aeval (v n j) q := by
    induction q using Polynomial.induction_on' with
    | add _ _ h₁ h₂ =>
      obtain ⟨p,hp,ep⟩ := h₁
      obtain ⟨r,hr,er⟩ := h₂
      exact ⟨p+r,by rw [map_add,hp,hr,map_add],fun n => by rw [map_add,ep,er,map_add]⟩
    | monomial m c =>
      obtain ⟨r,hr,er⟩ := coeff c c.property
      refine ⟨r * X j ^ m,?_,fun n => ?_⟩
      · rw [map_mul,hr,map_pow,aeval_X,Polynomial.aeval_monomial]
        rfl
      · rw [map_mul,er,map_pow,aeval_X,Polynomial.aeval_monomial]
        rfl
  apply transcendental_iff.mpr
  intro q hq
  obtain ⟨p,hp,ep⟩ := lift q
  apply Polynomial.map_injective (algebraMap A K) (show Function.Injective A.val from
    Subtype.val_injective)
  rw [Polynomial.map_zero]
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n,rfl⟩
  change (q.map (algebraMap A K)).eval (v n j) = 0
  rw [Polynomial.eval_map_algebraMap,← ep]
  exact h n p (hp.trans hq)

end PeriodFactor.FiniteMotion
