import PeriodFactor.MovingBasis
import PeriodFactor.ReverseShift
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Separate triangular derivations from polynomial point shifts

The split coordinates provide ordinary partial derivatives. Their values
on a fixed element are supported on its finitely many polynomial variables,
and every nonzero derivative strictly lowers one common total degree.
-/

noncomputable section
namespace PeriodFactor.Moving.Triangular
open MvPolynomial

section General
variable {A σ : Type*} [CommRing A]

/-- The Euler operator in one coordinate only rescales each monomial. -/
theorem euler_support (i : σ) (p : MvPolynomial σ A) :
    (X i * pderiv i p).support ⊆ p.support := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, Finset.mul_sum]
  apply MvPolynomial.support_sum.trans
  intro m hm
  obtain ⟨s,hs,h⟩ := Finset.mem_biUnion.mp hm
  rw [X_mul_pderiv_monomial] at h
  have e : m = s := Finset.mem_singleton.mp
    (MvPolynomial.support_monomial_subset (MvPolynomial.support_smul h))
  exact e.symm ▸ hs

/-- Multiplication by the variable adds one to a maximum-degree monomial. -/
theorem degree_drop {i : σ} {p : MvPolynomial σ A} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun s => (Finsupp.toMultiset s).card)
  have hs : Finsupp.single i 1 + m ∈ (X i * pderiv i p).support := by
    rw [support_X_mul]
    exact Finset.mem_map.mpr ⟨m,hm,rfl⟩
  have hl := Finset.le_sup (f := fun s => (Finsupp.toMultiset s).card) (euler_support i p hs)
  rw [totalDegree_eq, totalDegree_eq, he, Nat.lt_iff_add_one_le]
  simpa [add_comm] using hl

/-- Pull back ordinary partial derivatives along an arbitrary splitting.
Only the Tate condition is needed from the transport. -/
def of_transport (K : Type*) [Field K] [Algebra K A] {y : σ → A} {τ : A}
    (T : Transport y) (ht : T.rev τ = C τ) : Triangular K y τ where
  w _ := 1
  rank a := (T.encode a).totalDegree
  d i a := T.decode (pderiv i (T.encode a))
  S a := (T.encode a).vars
  finite i a h := by rw [pderiv_eq_zero_of_notMem_vars h, map_zero]
  add i a b := by rw [map_add, map_add, map_add]
  mul i a b := by
    rw [map_mul, pderiv_mul, map_add, map_mul, map_mul,
      T.decode_encode, T.decode_encode, add_comm]
  drop i a h := by
    rw [T.encode_decode]
    apply degree_drop
    intro e
    exact h (by rw [e, map_zero])
  diag i := by rw [T.encode_y, pderiv_X_self, map_one]
  lower i j h _ := by rw [T.encode_y, pderiv_X_of_ne (Ne.symm h), map_zero]
  stable i j := by
    rw [T.encode_y]
    by_cases h : i = j
    · subst j
      rw [pderiv_X_self, map_one]
      exact one_mem _
    · rw [pderiv_X_of_ne (Ne.symm h), map_zero]
      exact zero_mem _
  tate i := by
    have e : T.encode τ = C (⟨τ, T.mem_base_of_fixed ht⟩ : T.base) :=
      T.encode_base ⟨τ, T.mem_base_of_fixed ht⟩
    rw [e, pderiv_C, map_zero]

end General

open Numbers
variable {σ : Type} {y : σ → P}

theorem of_shifts (S : PointShifts y) : Nonempty (Triangular k y tau) := by
  obtain ⟨Q,hQ⟩ := S.coordinates rfl
  rw [← hQ]
  exact ⟨of_transport k Q.T Q.fixed_tau⟩

theorem iff_shifts : Nonempty (Triangular k y tau) ↔ Nonempty (PointShifts y) := by
  constructor
  · rintro ⟨T⟩
    exact T.pencil.map Pencil.pointShifts
  · rintro ⟨S⟩
    exact of_shifts S

end PeriodFactor.Moving.Triangular
