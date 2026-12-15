import RawSelection
import PeriodFactor.GradedTest

/-!
# Separation of nonzero finite combinations in a single weight

The indices of a weight fiber inject into the selected representatives
at that weight. Their quotient classes are linearly independent, so no
nontrivial combination descends into the algebra of lower weights.
-/
noncomputable section
namespace PeriodFactor.Numbers.Selection
open PeriodFactor.Moving

theorem separation {r : ℕ → Set ℂ} (D : Selection {(tau:ℂ)} r)
    (h : ∀ n, r n ⊆ P) (s : ℕ)
    (c : Fiber (fun i : D.Ix => i.1) s →₀ k) (hc : c ≠ 0) :
    (∑ j ∈ c.support, c j • ((D.picks h j.val : P) : ℂ)) ∈ Submodule.span k (r s) ∧
    (∑ j ∈ c.support, c j • ((D.picks h j.val : P) : ℂ)) ∉ lowerWeights {(tau:ℂ)} r s := by
  let u : Fiber (fun i : D.Ix => i.1) s → D.B s := fun j =>
    ⟨j.val.2.val, by
      rw [← congrArg D.B (show j.val.1 = s from j.property)]
      exact j.val.2.property⟩
  have hu : Function.Injective u := by
    rintro ⟨⟨m,a⟩,hm⟩ ⟨⟨n,b⟩,hn⟩ e
    change m = s at hm
    change n = s at hn
    subst m
    subst n
    have he : a = b := Subtype.ext (congrArg Subtype.val e)
    subst a
    rfl
  constructor
  · apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (D.sub s (u j).property))
  · intro he
    let q := weightProjection {(tau:ℂ)} r s
    have hi : LinearIndependent k (fun x : D.B s => q x.val) := D.indep s
    apply hc
    apply linearIndependent_iff.mp (hi.comp u hu) c
    rw [Finsupp.linearCombination_apply]
    have hz : q (∑ j ∈ c.support, c j • ((D.picks h j.val : P) : ℂ)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr he
    rw [map_sum] at hz
    simp_rw [map_smul] at hz
    exact hz

end PeriodFactor.Numbers.Selection

