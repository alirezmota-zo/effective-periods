module

public import PeriodFactor.KZ
public import PeriodFactor.Simplex

@[expose] public section


/-!
# Real-algebraic integral presentations by rational volumes

Given the sign reduction for real-algebraic polynomials, compile each domain
and the subgraphs of the positive and negative parts into rational Boolean
formulas. The pointwise inequality handles denominator zeros directly.
-/

namespace PeriodFactor.Numbers.KZ
open MeasureTheory
noncomputable section
open Set MvPolynomial
variable {n : ℕ}

private theorem measurable_poly (p : MvPolynomial (Fin n) ℚ) :
    Measurable (fun x : Fin n → ℝ => aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [aeval_C]; exact measurable_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,aeval_X]; exact hp.mul (measurable_pi_apply i)

private theorem measurable_semi {s : Set (Fin n → ℝ)} (h : Semi n s) : MeasurableSet s := by
  induction h with
  | lt p q => exact measurableSet_lt (measurable_poly p) (measurable_poly q)
  | le p q => exact measurableSet_le (measurable_poly p) (measurable_poly q)
  | inter _ _ h₁ h₂ => exact h₁.inter h₂
  | union _ _ h₁ h₂ => exact h₁.union h₂
  | compl _ h => exact h.compl

/-- At a zero of the denominator, both strict subgraphs are empty on the
positive half-line. The identity therefore holds pointwise. -/
private theorem below (a b y : ℝ) :
    (0 < y ∧ y < max (a/b) 0) ↔ (0 < y ∧ 0 < (a-y*b)*b) := by
  apply and_congr_right
  intro hy
  rw [lt_max_iff,or_iff_left hy.not_gt]
  rcases lt_trichotomy b 0 with h|h|h
  · rw [lt_div_iff_of_neg h,← zero_mul b,mul_lt_mul_right_of_neg h,sub_neg]
  · simp [h,hy.not_gt]
  · rw [lt_div_iff₀ h,← zero_mul b,mul_lt_mul_iff_of_pos_right h,sub_pos]

variable (sign : ∀ n (p : MvPolynomial (Fin n) realAlg),
    Semi n {x | 0 < (aeval x p : ℝ)})

include sign in
private theorem test_semi (t : MvPolynomial (Fin n) realAlg × Bool) :
    Semi n {x | 0 < (aeval x t.1 : ℝ) ↔ t.2 = true} := by
  rcases t with ⟨p,b⟩
  cases b with
  | false => simpa [Set.compl_setOf] using (sign n p).compl
  | true => simpa using sign n p

include sign in
private theorem clause_semi (l : List (MvPolynomial (Fin n) realAlg × Bool)) :
    Semi n {x | ∀ t ∈ l, 0 < (aeval x t.1 : ℝ) ↔ t.2 = true} := by
  induction l with
  | nil => simpa using Semi.le (n := n) 0 0
  | cons a l ih =>
    simp only [List.forall_mem_cons]
    exact (test_semi sign a).inter ih

include sign in
theorem domain_semi (p : Presentation n) : Semi n p.domain := by
  unfold Presentation.domain
  induction p.region with
  | nil => simpa using Semi.lt (n := n) 0 0
  | cons a l ih =>
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    exact (clause_semi sign a).union ih

include sign in
private theorem positive_integral {s : Set (Fin n → ℝ)} (hs : Semi n s)
    (p q : MvPolynomial (Fin n) realAlg)
    (hi : IntegrableOn (fun x => aeval x p / aeval x q) s) :
    ((∫ x in s, max (aeval x p / aeval x q) 0 : ℝ) : ℂ) ∈ P := by
  let g := fun x : Fin n → ℝ => max (aeval x p / aeval x q) 0
  let r := regionBetween (0 : (Fin n → ℝ) → ℝ) g s
  let i := (0 : Fin (n+1))
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).trans
    (MeasurableEquiv.prodComm (α := ℝ) (β := Fin n → ℝ))
  have hp : MeasurePreserving e volume volume :=
    Measure.measurePreserving_swap.comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i)
  have hd : Semi (n+1) (e ⁻¹' r) := by
    have h₁ := hs.pullback (fun j => X (R := ℚ) (i.succAbove j))
    have h₂ := Semi.lt (n := n+1) 0 (X i)
    have h₃ := sign (n+1)
      ((rename i.succAbove p - X i * rename i.succAbove q) * rename i.succAbove q)
    simp only [aeval_X,map_zero] at h₁ h₂
    simp only [map_mul,map_sub,aeval_X,aeval_rename] at h₃
    refine Eq.mpr (congrArg (Semi (n+1)) ?_) (h₁.inter (h₂.inter h₃))
    ext x
    change ((x ∘ i.succAbove) ∈ s ∧ 0 < x i ∧
      x i < max (aeval (x ∘ i.succAbove) p / aeval (x ∘ i.succAbove) q) 0) ↔ _
    exact and_congr_right (fun _ => below _ _ _)
  have hg : IntegrableOn g s := Integrable.pos_part hi
  have hn (x : Fin n → ℝ) (_ : x ∈ s) : 0 ≤ g x := le_max_right _ _
  have hv : volume (e ⁻¹' r) = ENNReal.ofReal (∫ x in s, g x) := by
    rw [hp.measure_preimage_equiv r, Measure.volume_eq_prod]
    have h := volume_regionBetween_eq_integral
      (f := (0 : (Fin n → ℝ) → ℝ)) (by exact integrableOn_zero) hg (measurable_semi hs) hn
    simpa only [sub_zero] using h
  have hmem := volume_mem hd (by rw [hv]; exact ENNReal.ofReal_ne_top)
  rw [measureReal_def,hv,ENNReal.toReal_ofReal (setIntegral_nonneg (measurable_semi hs) hn)] at hmem
  exact hmem

include sign in
theorem presentation_mem (p : Presentation n) (h : p.Valid) : (p.value : ℂ) ∈ P := by
  have hs := domain_semi sign p
  have hpos := positive_integral sign hs p.numerator p.denominator h.2
  have hneg := positive_integral sign hs (-p.numerator) p.denominator (by
    simp only [map_neg,neg_div]
    exact Integrable.neg h.2)
  simp only [map_neg,neg_div] at hneg
  have e := P.sub_mem hpos hneg
  have hd := integral_sub (Integrable.pos_part h.2) (Integrable.neg_part h.2)
  simp only [Presentation.integrand] at hd
  rw [← Complex.ofReal_sub,← hd] at e
  simp only [max_zero_sub_max_neg_zero_eq_self] at e
  exact e

include sign in
theorem periodRing_le_P : periodRing ≤ P := by
  apply Algebra.adjoin_le
  rintro _ ⟨x,⟨n,p,hp,rfl⟩,rfl⟩
  exact presentation_mem sign p hp

include sign in
theorem periodRing_eq_P : periodRing = P := le_antisymm (periodRing_le_P sign) P_le_periodRing

end
end PeriodFactor.Numbers.KZ
