module

public import PeriodFactor.KZ
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Minpoly.MinpolyDiv

@[expose] public section


/-!
# A single isolated real algebraic parameter for a polynomial

A finite list of real algebraic coefficients lies in a simple extension
of the rationals. The chosen generator is a simple root of its minimal
polynomial. The complementary factor stays nonzero throughout a closed
interval with rational endpoints surrounding this root.
-/

noncomputable section
namespace PeriodFactor.Numbers.Sturm
open Polynomial KZ

theorem isolate (r : ℝ) (hr : IsAlgebraic ℚ r) :
    ∃ (a b : ℚ) (p : ℚ[X]) (f : ℝ[X]),
      (a : ℝ) < r ∧ r < (b : ℝ) ∧ p.map (algebraMap ℚ ℝ) = (X - C r) * f ∧
      (∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), f.eval t ≠ 0) := by
  let f := minpolyDiv ℚ r
  have h : f.eval r ≠ 0 := by
    unfold f
    rw [eval_minpolyDiv_self]
    exact (minpoly.irreducible hr.isIntegral).separable.aeval_derivative_ne_zero
      (minpoly.aeval ℚ r)
  have ho : IsOpen {x : ℝ | f.eval x ≠ 0} := isOpen_ne_fun f.continuous continuous_const
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds h)
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hl
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn hu
  refine ⟨a,b,minpoly ℚ r,f,ha',hb,?_,?_⟩
  · rw [mul_comm]
    exact (minpolyDiv_spec ℚ r).symm
  · intro t ht
    exact hs ⟨ha.trans_le ht.1,ht.2.trans_lt hb'⟩

theorem primitive {n : ℕ} (p : MvPolynomial (Fin n) realAlg) :
    ∃ r : ℝ, IsAlgebraic ℚ r ∧ ∀ c ∈ p.coeffs, ∃ q : ℚ[X],
      (q.map (algebraMap ℚ ℝ)).eval r = (c : ℝ) := by
  let E := IntermediateField.adjoin ℚ (p.coeffs : Set realAlg)
  letI : FiniteDimensional ℚ E :=
    IntermediateField.finiteDimensional_adjoin fun c _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).isIntegral
  let b := Field.powerBasisOfFiniteOfSeparable ℚ E
  let j : E →ₐ[ℚ] ℝ := realAlg.val.comp E.val
  refine ⟨j b.gen,mem_algebraicClosure_iff.mp b.gen.val.property,?_⟩
  intro c hc
  let d : E := ⟨c,IntermediateField.subset_adjoin ℚ _ hc⟩
  obtain ⟨q,hq⟩ := b.exists_eq_aeval' d
  refine ⟨q,?_⟩
  rw [eval_map_algebraMap,aeval_algHom_apply,← hq]
  rfl

end PeriodFactor.Numbers.Sturm
