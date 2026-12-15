import PeriodFactor.Split
import Mathlib.Algebra.Polynomial.Degree.Domain

/-!
# Factors invariant under polynomial families

Each orbit is a polynomial with value at zero the original element.
No group law and no commutation of the families is required.
-/
namespace PeriodFactor.Factors
open Polynomial
variable {A : Type*} [CommRing A] [IsDomain A]

/-- A nonzero invariant product has invariant factors. -/
theorem orbit_constant (T : A →+* Polynomial A) (h : ∀ a, (T a).eval 0 = a)
    {p q : A} (hn : p * q ≠ 0) (hf : T (p * q) = C (p * q)) :
    T p = C p ∧ T q = C q := by
  have ha (a : A) (hz : a ≠ 0) : T a ≠ 0 := by
    intro he
    apply hz
    rw [← h a, he, eval_zero]
  have hp := ha _ (left_ne_zero_of_mul hn)
  have hq := ha _ (right_ne_zero_of_mul hn)
  rw [map_mul] at hf
  have hz := congrArg Polynomial.natDegree hf
  rw [natDegree_mul hp hq, natDegree_C] at hz
  have hs (a : A) (h0 : (T a).natDegree = 0) : T a = C a := by
    have ht := eq_C_of_natDegree_eq_zero h0
    have hs' := h a
    rw [ht, eval_C] at hs'
    exact ht.trans (congrArg C hs')
  exact ⟨hs _ (by omega), hs _ (by omega)⟩

/-- Descent of both factors to a specified common fixed subring. -/
theorem factorially_closed {ι : Type*} (T : ι → A →+* Polynomial A)
    (h : ∀ i a, (T i a).eval 0 = a) (S : Subring A)
    (hS : ∀ a, a ∈ S ↔ ∀ i, T i a = C a)
    {p q : A} (hn : p * q ≠ 0) (hs : p * q ∈ S) : p ∈ S ∧ q ∈ S := by
  have hi (i : ι) := orbit_constant (T i) (h i) hn ((hS _).mp hs i)
  exact ⟨(hS _).mpr (fun i => (hi i).1), (hS _).mpr (fun i => (hi i).2)⟩
end PeriodFactor.Factors
