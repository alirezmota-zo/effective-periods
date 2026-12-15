module

public import PeriodFactor.Logarithms

@[expose] public section


/-!
# Logarithmic simplex integrals of arbitrary length

The domain is the ordered open simplex between real algebraic endpoints.
Letters at either endpoint are allowed when absolute convergence holds.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Set MeasureTheory MvPolynomial

variable {d : ℕ}

theorem Semi.pullback {m : ℕ} {s : Set (Fin m → ℝ)} (hs : Semi m s)
    (Y : Fin m → MvPolynomial (Fin d) ℚ) :
    Semi d ((fun x : Fin d → ℝ ↦ fun i ↦ aeval x (Y i)) ⁻¹' s) := by
  induction hs with
  | lt p q =>
    have h := Semi.lt (n := d) (aeval Y p) (aeval Y q)
    simp only [comp_aeval_apply] at h
    exact h
  | le p q =>
    have h := Semi.le (n := d) (aeval Y p) (aeval Y q)
    simp only [comp_aeval_apply] at h
    exact h
  | inter _ _ ih ik => exact ih.inter ik
  | union _ _ ih ik => exact ih.union ik
  | compl _ ih => exact ih.compl

theorem Semi.all {ι : Type*} [Fintype ι] {p : ι → (Fin d → ℝ) → Prop}
    (hp : ∀ i, Semi d {x | p i x}) : Semi d {x | ∀ i, p i x} := by
  classical
  have H (s : Finset ι) : Semi d {x | ∀ i ∈ s, p i x} := by
    induction s using Finset.induction_on with
    | empty => simpa using Semi.le (n := d) 0 0
    | @insert i s _ ih =>
      simp only [Finset.forall_mem_insert]
      exact (hp i).inter ih
  simpa using H Finset.univ

theorem semi_open_interval {a b : ℝ} (ha : IsAlgebraic ℚ a)
    (hb : IsAlgebraic ℚ b) (i : Fin d) : Semi d {x | x i ∈ Ioo a b} := by
  have h₁ := ((cut_mem ha).pullback (fun _ ↦ X (R := ℚ) i)).compl
  have h₂ := ((cut_mem hb.neg).pullback (fun _ ↦ -X (R := ℚ) i)).compl
  refine Eq.mpr (congrArg (Semi d) ?_) (h₁.inter h₂)
  ext x
  simp [Set.mem_Ioo]

def simplex (d : ℕ) (a b : ℝ) : Set (Fin d → ℝ) :=
  {x | (∀ i, x i ∈ Ioo a b) ∧ StrictMono x}

theorem semi_simplex {a b : ℝ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    Semi d (simplex d a b) := by
  have H : Semi d {x | ∀ i j, i < j → x i < x j} := by
    apply Semi.all
    intro i
    apply Semi.all
    intro j
    by_cases h : i < j
    · simpa [h] using Semi.lt (n := d) (X i) (X j)
    · simpa [h] using Semi.le (n := d) 0 0
  exact (Semi.all (semi_open_interval ha hb)).inter H

/-- Logarithmic iterated integrals with rational letters. -/
theorem simplex_mem {a b : ℝ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    (w : Fin d → ℚ) (hn : ∀ i, (w i : ℝ) ∉ Ioo a b)
    (hi : IntegrableOn (fun x : Fin d → ℝ ↦ ∏ i, (x i - (w i : ℝ))⁻¹) (simplex d a b)) :
    ((∫ x in simplex d a b, ∏ i, (x i - (w i : ℝ))⁻¹ : ℝ) : ℂ) ∈ P := by
  let q : MvPolynomial (Fin d) ℚ := ∏ i, (X i - C (w i))
  have he (x : Fin d → ℝ) : aeval x q = ∏ i, (x i - (w i : ℝ)) := by
    simp only [q, map_prod, map_sub, aeval_X, aeval_C]
    rfl
  have hq : ∀ x ∈ simplex d a b, aeval x q ≠ 0 := by
    intro x hx
    rw [he]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact sub_ne_zero.mpr (fun h ↦ hn i (h ▸ hx.1 i))
  have H := integral_mem (semi_simplex ha hb) 1 q hq (by
    simpa only [map_one, one_div, he, Finset.prod_inv_distrib] using hi)
  simpa only [map_one, one_div, he, Finset.prod_inv_distrib] using H

/-- A Gaussian rational polynomial written as its real and imaginary parts. -/
def GaussianPoly (f : (Fin d → ℝ) → ℂ) : Prop :=
  ∃ p q : MvPolynomial (Fin d) ℚ, ∀ x, (f x).re = aeval x p ∧ (f x).im = aeval x q

theorem GaussianPoly.mul {f g : (Fin d → ℝ) → ℂ}
    (hf : GaussianPoly f) (hg : GaussianPoly g) : GaussianPoly (fun x ↦ f x * g x) := by
  obtain ⟨p, q, hf⟩ := hf
  obtain ⟨u, v, hg⟩ := hg
  refine ⟨p*u-q*v, p*v+q*u, fun x ↦ ?_⟩
  simp only [Complex.mul_re, Complex.mul_im, (hf x).1, (hf x).2, (hg x).1, (hg x).2,
    map_sub, map_add, map_mul, and_self]

theorem GaussianPoly.prod {ι : Type*} [Fintype ι] {f : ι → (Fin d → ℝ) → ℂ}
    (hf : ∀ i, GaussianPoly (f i)) : GaussianPoly (fun x ↦ ∏ i, f i x) := by
  classical
  have h (s : Finset ι) : GaussianPoly (fun x ↦ ∏ i ∈ s, f i x) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,0,by simp⟩
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hf i).mul ih
  exact h Finset.univ

/-- Integrating the reciprocal of a nonvanishing Gaussian rational polynomial
reduces to two convergent real rational integrals with a common denominator. -/
theorem GaussianPoly.integral_inv_mem {f : (Fin d → ℝ) → ℂ} {s : Set (Fin d → ℝ)}
    (hf : GaussianPoly f) (hs : Semi d s) (hn : ∀ x ∈ s, f x ≠ 0)
    (hi : IntegrableOn (fun x ↦ (f x)⁻¹) s) :
    (∫ x in s, (f x)⁻¹) ∈ P := by
  obtain ⟨p, q, h⟩ := hf
  let D := p*p + q*q
  have he (x : Fin d → ℝ) : aeval x D = Complex.normSq (f x) := by
    simp only [D, map_mul, map_add, Complex.normSq_apply, (h x).1, (h x).2]
  have hD : ∀ x ∈ s, aeval x D ≠ 0 := by
    intro x hx
    rw [he]
    exact (Complex.normSq_pos.mpr (hn x hx)).ne'
  have hr : (fun x : Fin d → ℝ ↦ aeval x p / aeval x D) = fun x ↦ ((f x)⁻¹).re := by
    funext x
    rw [he, Complex.inv_re, (h x).1]
  have hm : (fun x : Fin d → ℝ ↦ aeval x (-q) / aeval x D) = fun x ↦ ((f x)⁻¹).im := by
    funext x
    rw [he, Complex.inv_im, map_neg, (h x).2]
  have r := integral_mem hs p D hD (by rw [hr]; exact Integrable.re hi)
  have m := integral_mem hs (-q) D hD (by rw [hm]; exact Integrable.im hi)
  rw [hr] at r
  rw [hm] at m
  rw [← setIntegral_re_add_im hi]
  exact P.add_mem r (P.mul_mem m I_mem)

/-- Ordered logarithmic integrals with arbitrary Gaussian rational letters
and real algebraic endpoints. -/
theorem gaussian_simplex_mem {a b : ℝ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b)
    (w u : Fin d → ℚ)
    (hn : ∀ i, ∀ t ∈ Ioo a b, (t : ℂ) ≠ (w i : ℂ) + u i * Complex.I)
    (hi : IntegrableOn (fun x : Fin d → ℝ ↦ ∏ i,
      ((x i : ℂ) - ((w i : ℂ) + u i * Complex.I))⁻¹) (simplex d a b)) :
    (∫ x in simplex d a b, ∏ i, ((x i : ℂ) - ((w i : ℂ) + u i * Complex.I))⁻¹) ∈ P := by
  let f := fun (i : Fin d) (x : Fin d → ℝ) ↦ (x i : ℂ) - ((w i : ℂ) + u i * Complex.I)
  have hf : ∀ i, GaussianPoly (f i) := by
    intro i
    refine ⟨X i - C (w i), -C (u i), fun x ↦ ?_⟩
    simp [f]
  simp only [Finset.prod_inv_distrib] at hi ⊢
  apply (GaussianPoly.prod hf).integral_inv_mem (semi_simplex ha hb) _ hi
  intro x hx
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hn i _ (hx.1 i))

end PeriodFactor.Numbers
