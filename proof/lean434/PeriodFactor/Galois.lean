import PeriodFactor.Numbers
import PeriodFactor.CMTypes
import Mathlib.NumberTheory.Real.Irrational

/-!
# CM labels indexed by embeddings of the algebraic numbers

We use finite dependence directly. A label may inspect only finitely many
algebraic numbers on which every embedding commutes with conjugation. The
embedding index is not quotiented, so equality of labels is function equality.
-/

noncomputable section
namespace PeriodFactor.Numbers.Galois
open ComplexConjugate

abbrev Γ := k →ₐ[ℚ] ℂ

/-- The distinguished embedding of algebraic numbers in the complex numbers. -/
def inclusion : Γ := (algebraicClosure ℚ ℂ).val

/-- Complex conjugation on the target of an embedding. -/
def c (γ : Γ) : Γ :=
  (Complex.conjAe.toAlgHom.restrictScalars ℚ).comp γ

@[simp] theorem c_apply (γ : Γ) (z : k) : c γ z = conj (γ z) := rfl

theorem invol : Function.Involutive c := by
  intro γ
  exact AlgHom.ext fun z => Complex.conj_conj (γ z)

/-- Conjugation on the subfield of algebraic numbers. -/
def bar (z : k) : k := ⟨conj (z : ℂ), mem_algebraicClosure_iff.mpr
  (IsAlgebraic.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ)
    (mem_algebraicClosure_iff.mp z.property))⟩

def Commutes (z : k) : Prop := ∀ γ : Γ, γ (bar z) = conj (γ z)

/-- A locally constant label that only uses inputs commuting with conjugation. -/
def ok (n : Γ → ℕ) : Prop :=
  ∃ s : Finset k, (∀ z ∈ s, Commutes z) ∧
    ∀ γ δ : Γ, (∀ z ∈ s, γ z = δ z) → n γ = n δ

theorem const_ok (m : ℕ) : ok (fun _ => m) :=
  ⟨∅, by simp, fun _ _ _ => rfl⟩

private theorem binary {n f : Γ → ℕ} (hn : ok n) (hf : ok f) (op : ℕ → ℕ → ℕ) :
    ok (fun γ => op (n γ) (f γ)) := by
  classical
  obtain ⟨s, hs, h⟩ := hn
  obtain ⟨t, ht, g⟩ := hf
  refine ⟨s ∪ t, fun z hz => (Finset.mem_union.mp hz).elim (hs z) (ht z), ?_⟩
  intro γ δ he
  exact congrArg₂ op (h γ δ (fun z hz => he z (Finset.mem_union_left _ hz)))
    (g γ δ (fun z hz => he z (Finset.mem_union_right _ hz)))

theorem add_ok {n f : Γ → ℕ} (hn : ok n) (hf : ok f) :
    ok (fun γ => n γ + f γ) := binary hn hf (· + ·)

theorem sub_ok {n f : Γ → ℕ} (hn : ok n) (hf : ok f) :
    ok (fun γ => n γ - f γ) := binary hn hf (· - ·)

def i : k := ⟨Complex.I, mem_algebraicClosure_iff.mpr (by
  apply IsAlgebraic.of_pow (n := 4) (by decide)
  rw [Complex.I_pow_four]
  exact isAlgebraic_one)⟩

theorem image_i (γ : Γ) : γ i = Complex.I ∨ γ i = -Complex.I := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  have h : i ^ 2 = -1 := Subtype.ext Complex.I_sq
  rw [← map_pow, h, map_neg, map_one, Complex.I_sq]

theorem i_commutes : Commutes i := by
  intro γ
  have h : bar i = -i := Subtype.ext Complex.conj_I
  rw [h, map_neg]
  rcases image_i γ with h | h <;> simp [h]

/-- The orientation given by the chosen image of i. -/
def e (γ : Γ) : Bool := decide (γ i = Complex.I)

theorem orient (γ : Γ) : e (c γ) = !(e γ) := by
  have hne : -Complex.I ≠ Complex.I := neg_ne_self.mpr Complex.I_ne_zero
  rcases image_i γ with h | h <;> simp [e, h, hne]

theorem layer_ok {n : Γ → ℕ} (hn : ok n) (j : ℕ) : ok (CM.layer c e n j) := by
  classical
  obtain ⟨s, hs, h⟩ := hn
  refine ⟨insert i s, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact i_commutes
    · exact hs z hz
  · intro γ δ hγ
    have hi : e γ = e δ := by unfold e; rw [hγ i (by simp)]
    have he : ∀ z ∈ s, γ z = δ z := fun z hz => hγ z (Finset.mem_insert_of_mem hz)
    have hec := h (c γ) (c δ) (fun z hz => congrArg conj (he z hz))
    rw [CM.layer, CM.layer, hi, h γ δ he, hec]

private theorem sqrt_sq : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]

def r : k := ⟨↑(Real.sqrt 2), mem_algebraicClosure_iff.mpr (by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [sqrt_sq, ← one_add_one_eq_two]
  exact isAlgebraic_one.add isAlgebraic_one)⟩

theorem r_sq : r ^ 2 = 2 := by
  apply Subtype.ext
  change (inclusion r) ^ 2 = inclusion 2
  rw [map_ofNat]
  exact sqrt_sq

theorem image_r (γ : Γ) : γ r = (↑(Real.sqrt 2) : ℂ) ∨ γ r = -(↑(Real.sqrt 2) : ℂ) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, r_sq, map_ofNat, sqrt_sq]

theorem r_commutes : Commutes r := by
  intro γ
  have hr : bar r = r := Subtype.ext (Complex.conj_ofReal _)
  rw [hr]
  rcases image_r γ with h | h <;> simp [h]

open Polynomial in
/-- The nonidentity embedding of the real quadratic subfield extends to k.
The degree lower bound follows from irrationality of the real square root. -/
theorem flips_sqrt : ∃ γ : Γ, γ r = -(↑(Real.sqrt 2) : ℂ) := by
  have hi := Algebra.IsIntegral.isIntegral (R := ℚ) r
  have hdeg : (minpoly ℚ r).natDegree ≠ 1 := by
    intro he
    obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp he
    have heq := congrArg inclusion hq
    rw [AlgHom.commutes] at heq
    apply irrational_sqrt_two.ne_rat q
    apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast]
    exact heq.symm
  have hp : (X ^ 2 - C 2 : Polynomial ℚ) = minpoly ℚ r := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
      (monic_X_pow_sub_C _ (by decide))
    · apply minpoly.dvd
      rw [map_sub, map_pow, aeval_X, aeval_C, map_ofNat, r_sq, sub_self]
    · rw [natDegree_X_pow_sub_C]
      have := minpoly.natDegree_pos hi
      omega
  apply IntermediateField.exists_algHom_of_splits_of_aeval
    (fun z => ⟨Algebra.IsIntegral.isIntegral z, IsAlgClosed.splits _⟩)
  rw [← hp, map_sub, map_pow, aeval_X, aeval_C, map_ofNat, neg_sq, sqrt_sq, sub_self]

/-- The two characters test the choices of i and i√2, respectively. -/
def first (γ : Γ) : ℕ := if e γ then 1 else 0
def second (γ : Γ) : ℕ :=
  if γ r = (↑(Real.sqrt 2) : ℂ) then first γ else 1 - first γ

theorem first_ok : ok first := by
  classical
  refine ⟨{i}, ?_, ?_⟩
  · simpa using i_commutes
  · intro γ δ h
    unfold first e
    rw [h i (by simp)]

theorem second_ok : ok second := by
  classical
  refine ⟨{r,i}, ?_, ?_⟩
  · simp [r_commutes, i_commutes]
  · intro γ δ h
    unfold second first e
    rw [h i (by simp), h r (by simp)]

theorem first_type : CM.Weight c 1 first := by
  intro γ
  simp only [first, orient]
  cases e γ <;> decide

theorem second_type : CM.Weight c 1 second := by
  intro γ
  have hc : c γ r = γ r := by
    rw [c_apply, ← r_commutes γ]
    exact congrArg γ (show bar r = r from Subtype.ext (Complex.conj_ofReal _))
  rw [second, second, hc]
  have := first_type γ
  split <;> omega

theorem distinct : first ≠ second := by
  obtain ⟨γ, hγ⟩ := flips_sqrt
  intro h
  have he := congrFun h γ
  have hr : (↑(Real.sqrt 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by norm_num)).ne'
  rw [second, if_neg (hγ ▸ neg_ne_self.mpr hr)] at he
  omega

theorem noncomplementary : first ≠ (fun x => 1 - second x) := by
  intro h
  have he : first inclusion = 1 - second inclusion := congrFun h inclusion
  rw [second, if_pos (show inclusion r = (↑(Real.sqrt 2) : ℂ) from rfl)] at he
  omega

/-- Two distinct unordered pairs of complementary types exist on the actual
embedding space, with no assumption about the arithmetic of periods. -/
theorem twoPairs : ∃ u v, ok u ∧ CM.Weight c 1 u ∧ ok v ∧ CM.Weight c 1 v ∧
    u ≠ v ∧ u ≠ (fun x => 1 - v x) :=
  ⟨first, second, first_ok, first_type, second_ok, second_type, distinct, noncomplementary⟩

theorem ir_commutes : Commutes (i * r) := by
  intro γ
  have h : bar (i * r) = bar i * bar r := Subtype.ext (map_mul (conj : ℂ →+* ℂ) _ _)
  rw [h, map_mul, i_commutes γ, r_commutes γ, map_mul, map_mul]

/-- The second indicator is exactly the choice of image of √(-2). -/
theorem second_eq (γ : Γ) :
    second γ = if γ (i * r) = (i * r : k).val then 1 else 0 := by
  have hr : (↑(Real.sqrt 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by norm_num)).ne'
  have hi : -Complex.I ≠ Complex.I := neg_ne_self.mpr Complex.I_ne_zero
  have hnr := neg_ne_self.mpr hr
  have hne := neg_ne_self.mpr (mul_ne_zero Complex.I_ne_zero hr)
  change second γ = if γ (i * r) = Complex.I * (↑(Real.sqrt 2) : ℂ) then 1 else 0
  rcases image_r γ with hr' | hr' <;> rcases image_i γ with hi' | hi' <;>
    simp [second, first, e, map_mul, hr', hi', hi, hnr, hne]

/-- A totally real algebraic number, tested against all embeddings of k. -/
def realAtAllPlaces (x : k) : Prop := ∀ γ : Γ, conj (γ x) = γ x

/-- The admissible coordinates are precisely sums of a totally real number
and i times a totally real number. -/
theorem commutes_iff (z : k) :
    Commutes z ↔ ∃ x y : k, realAtAllPlaces x ∧ realAtAllPlaces y ∧ z = x + i*y := by
  constructor
  · intro h
    refine ⟨(z+bar z)/2, -(i*(z-bar z))/2, ?_, ?_, ?_⟩
    · intro γ
      simp only [map_div₀, map_add, map_ofNat, h γ, Complex.conj_conj]
      rw [add_comm]
    · intro γ
      have hi : conj (γ i) = -γ i := by
        rw [← i_commutes γ, show bar i = -i from Subtype.ext Complex.conj_I, map_neg]
      simp only [map_div₀, map_sub, map_mul, map_neg, map_ofNat, h γ, Complex.conj_conj, hi]
      ring
    · have hi : i ^ 2 = -1 := Subtype.ext Complex.I_sq
      calc
        z = (z + bar z)/2 - i^2 * (z - bar z)/2 := by rw [hi]; ring
        _ = _ := by ring
  · rintro ⟨x,y,hx,hy,rfl⟩ γ
    have hi (δ : Γ) : conj (δ i) = -δ i := by
      rw [← i_commutes δ, show bar i = -i from Subtype.ext Complex.conj_I, map_neg]
    have hb : bar (x + i*y) = x + (-i)*y := by
      apply inclusion.injective
      change conj (inclusion (x + i*y)) = inclusion (x + (-i)*y)
      rw [map_add, map_mul, map_add, map_mul, hx, hi, hy, map_add, map_mul, map_neg]
    rw [hb, map_add, map_mul, map_neg, map_add, map_mul, map_add, map_mul, hx, hi, hy]

end PeriodFactor.Numbers.Galois
