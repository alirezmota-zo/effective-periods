import PeriodFactor.FiniteVariation
import PeriodFactor.LinearCompactness

/-!
# Assembly of finite infinitesimal solutions

Linear compactness, applied to rows indexed by relations and arbitrary
linear functionals of their remainders, supplies one solution to all the
equations simultaneously. Testing by the entire dual detects zero.
-/
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000
namespace PeriodFactor.Numbers.Responses
open MvPolynomial IntegralVariation
variable {σ Y : Type} {y : σ → P} (R : Responses y Y)

private theorem zero_dual {V : Type} [AddCommGroup V] [Module k V] (v : V)
    (h : ∀ f : Module.Dual k V, f v = 0) : v = 0 := by
  let b := Module.Free.chooseBasis k V
  apply b.repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  rw [Finsupp.zero_apply]
  exact h (b.coord i)

/-- The finite tests are equivalent to the existence of compatible choices. -/
theorem solvable_iff : R.FiniteSolvable ↔
    ∃ f : Y → k, ∀ F, realize y F = 0 → realize y (differentiate (R.choice f) F) = 0 := by
  classical
  constructor
  · intro hs
    let Z := Relation y × Module.Dual k (MvPolynomial σ P)
    have rows (z : Z) : Equation (fun f =>
        z.2 (realize y (differentiate (R.choice f) z.1.val))) :=
      R.scalar_equation z.1.val (z.2.comp (realize y).toLinearMap)
    unfold Equation at rows
    choose coeff c eqn using rows
    have hex (s : Finset Z) : ∃ f : Y → k, ∀ z ∈ s,
        Finsupp.linearCombination k f (coeff z) = -c z := by
      obtain ⟨f,hf⟩ := hs (s.image Prod.fst)
      refine ⟨f,fun z hz => ?_⟩
      apply eq_neg_of_add_eq_zero_left
      rw [← eqn z f]
      dsimp only
      rw [hf _ (Finset.mem_image_of_mem _ hz),map_zero]
    obtain ⟨f,hf⟩ := linear_compactness coeff (fun z => -c z) hex
    refine ⟨f,fun F hF => zero_dual (V := MvPolynomial σ P) (realize y (differentiate (R.choice f) F)) ?_⟩
    intro L
    let z : Z := (⟨F,hF⟩,L)
    exact (eqn z f).trans (by rw [hf z,neg_add_cancel])
  · rintro ⟨f,hf⟩ s
    exact ⟨f,fun F _ => hf F.val F.property⟩

def variation (hs : R.FiniteSolvable) : IntegralVariation y where
  rank := R.rank
  variation := R.choice (R.solvable_iff.mp hs).choose
  lower := R.choice_lower _
  relations := (R.solvable_iff.mp hs).choose_spec

end PeriodFactor.Numbers.Responses
