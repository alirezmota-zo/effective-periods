module

public import PeriodFactor.SignFunctions
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.EraseLead

@[expose] public section


/-!
# Remainders of polynomial families under specialization

A polynomial with a nonzero leading coefficient can lose degree at a
particular point. We split on its leading coefficient using the function
a ↦ a · a⁻¹. On the nonzero branch a globally monic replacement permits
division in the function ring. On the zero branch we remove the leading
term and recurse on a strictly smaller degree.
-/

namespace PeriodFactor.Numbers.Sturm
open Polynomial
noncomputable section
variable {n : ℕ}

private def reciprocal (a : D n) : D n := ⟨_, inv a.property⟩

private theorem at_reciprocal (x : Fin n → ℝ) (a : D n) :
    atPt x (reciprocal a) = (atPt x a)⁻¹ := rfl

private def normalized (g : Polynomial ↥(D n)) : Polynomial ↥(D n) :=
  X ^ g.natDegree + C (reciprocal g.leadingCoeff) * g.eraseLead

private theorem normalized_monic {g : Polynomial ↥(D n)} (hg : g ≠ 0) :
    (normalized g).Monic := by
  apply monic_X_pow_add
  rw [C_mul']
  exact (degree_smul_le _ _).trans_lt ((degree_eraseLead_lt hg).trans_eq
    (degree_eq_natDegree hg))

private theorem map_decomposition (g : Polynomial ↥(D n)) (x : Fin n → ℝ) :
    g.eraseLead.map (atPt x) + C (atPt x g.leadingCoeff) * X ^ g.natDegree =
      g.map (atPt x) := by
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X] using
    congrArg (Polynomial.map (atPt x)) g.eraseLead_add_C_mul_X_pow

private theorem map_normalized (g : Polynomial ↥(D n)) (x : Fin n → ℝ)
    (hx : atPt x g.leadingCoeff ≠ 0) :
    (normalized g).map (atPt x) =
      g.map (atPt x) * C ((g.map (atPt x)).leadingCoeff)⁻¹ := by
  rw [normalized,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_mul,Polynomial.map_C,at_reciprocal,
    leadingCoeff_map_of_leadingCoeff_ne_zero _ hx,← map_decomposition g x,
    mul_comm (_ + _),mul_add,← mul_assoc,← map_mul,inv_mul_cancel₀ hx,map_one,one_mul,add_comm]

/-- Every real point sees exactly its own Euclidean remainder, including
points where the divisor specializes to zero. -/
theorem remainder (f g : Polynomial ↥(D n)) :
    ∃ r : Polynomial ↥(D n), ∀ x, r.map (atPt x) = f.map (atPt x) % g.map (atPt x) := by
  induction g using (InvImage.wf (fun p : Polynomial ↥(D n) => p.degree)
      wellFounded_lt).induction with
  | h g ih =>
    by_cases hg : g = 0
    · exact ⟨f, fun x => by simp [hg]⟩
    obtain ⟨r,hr⟩ := ih g.eraseLead (degree_eraseLead_lt hg)
    let e := g.leadingCoeff * reciprocal g.leadingCoeff
    refine ⟨C e * (f %ₘ normalized g) + C (1-e) * r, fun x => ?_⟩
    have he : atPt x e = atPt x g.leadingCoeff * (atPt x g.leadingCoeff)⁻¹ := by
      rw [show e = _ from rfl,map_mul,at_reciprocal]
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_C,map_sub,map_one,he]
    by_cases hx : atPt x g.leadingCoeff = 0
    · have hdrop := map_decomposition g x
      rw [hx,map_zero,zero_mul,add_zero] at hdrop
      rw [hx,zero_mul,map_zero,zero_mul,zero_add,sub_zero,map_one,one_mul,hr,hdrop]
    · rw [mul_inv_cancel₀ hx,map_one,one_mul,sub_self,map_zero,zero_mul,add_zero,
        map_modByMonic _ (normalized_monic hg),map_normalized g x hx,Polynomial.mod_def]

end
end PeriodFactor.Numbers.Sturm
