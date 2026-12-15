module

public import PeriodFactor.Simplex

@[expose] public section


/-!
# Rational functions in two independent sets of real variables

A quotient of Gaussian rational polynomials reduces, by taking real and
imaginary parts, to two rational integrals. Concatenating the two blocks
of coordinates is a volume-preserving change of variables.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Set MeasureTheory MvPolynomial

theorem GaussianPoly.integral_div_mem {d : ℕ} {f g : (Fin d → ℝ) → ℂ}
    {s : Set (Fin d → ℝ)} (hf : GaussianPoly f) (hg : GaussianPoly g) (hs : Semi d s)
    (hn : ∀ x ∈ s, g x ≠ 0) (hi : IntegrableOn (fun x ↦ f x / g x) s) :
    (∫ x in s, f x / g x) ∈ P := by
  obtain ⟨p, q, h⟩ := hf
  obtain ⟨r, t, k⟩ := hg
  let D := r*r + t*t
  have he (x : Fin d → ℝ) : aeval x D = Complex.normSq (g x) := by
    simp only [D, map_mul, map_add, Complex.normSq_apply, (k x).1, (k x).2]
  have hD : ∀ x ∈ s, aeval x D ≠ 0 := by
    intro x hx
    rw [he]
    exact (Complex.normSq_pos.mpr (hn x hx)).ne'
  have hr : (fun x : Fin d → ℝ ↦ aeval x (p*r+q*t) / aeval x D) =
      fun x ↦ (f x / g x).re := by
    funext x
    rw [he, Complex.div_re, map_add, map_mul, map_mul, (h x).1, (h x).2,
      (k x).1, (k x).2, add_div]
  have hm : (fun x : Fin d → ℝ ↦ aeval x (q*r-p*t) / aeval x D) =
      fun x ↦ (f x / g x).im := by
    funext x
    rw [he, Complex.div_im, map_sub, map_mul, map_mul, (h x).1, (h x).2,
      (k x).1, (k x).2, sub_div]
  have hre := integral_mem hs (p*r+q*t) D hD (by rw [hr]; exact Integrable.re hi)
  have him := integral_mem hs (q*r-p*t) D hD (by rw [hm]; exact Integrable.im hi)
  rw [hr] at hre
  rw [hm] at him
  rw [← setIntegral_re_add_im hi]
  exact P.add_mem hre (P.mul_mem him I_mem)

theorem prod_integral_mem {d : ℕ} {s t : Set (Fin d → ℝ)}
    (hs : Semi d s) (ht : Semi d t)
    {F G : ((Fin d → ℝ) × (Fin d → ℝ)) → ℂ}
    (hf : GaussianPoly (fun x : Fin (d+d) → ℝ ↦
      F (fun i ↦ x (Fin.castAdd d i), fun i ↦ x (Fin.natAdd d i))))
    (hg : GaussianPoly (fun x : Fin (d+d) → ℝ ↦
      G (fun i ↦ x (Fin.castAdd d i), fun i ↦ x (Fin.natAdd d i))))
    (hn : ∀ z ∈ s ×ˢ t, G z ≠ 0)
    (hi : IntegrableOn (fun z ↦ F z / G z) (s ×ˢ t)) :
    (∫ z in s ×ˢ t, F z / G z) ∈ P := by
  let e₁ := (MeasurableEquiv.piCongrLeft (fun _ : Fin (d+d) ↦ ℝ)
    (finSumFinEquiv : Fin d ⊕ Fin d ≃ Fin (d+d))).symm
  let e₂ := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d ↦ ℝ)
  let e := e₁.trans e₂
  have hp : MeasurePreserving e volume volume :=
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d ↦ ℝ)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin (d+d) ↦ ℝ)
        (finSumFinEquiv : Fin d ⊕ Fin d ≃ Fin (d+d))).symm
  have hs' : Semi (d+d) (e ⁻¹' (s ×ˢ t)) := by
    have h₁ := hs.pullback (fun i ↦ X (R := ℚ) (Fin.castAdd d i))
    have h₂ := ht.pullback (fun i ↦ X (R := ℚ) (Fin.natAdd d i))
    simp only [aeval_X] at h₁ h₂
    exact h₁.inter h₂
  rw [← hp.setIntegral_preimage_emb e.measurableEmbedding (fun z ↦ F z / G z) (s ×ˢ t)]
  exact GaussianPoly.integral_div_mem (f := F ∘ e) (g := G ∘ e) hf hg hs'
    (fun x hx ↦ hn (e x) hx) ((hp.integrableOn_comp_preimage e.measurableEmbedding).mpr hi)

end PeriodFactor.Numbers
