import PeriodFactor.Subfamily

/-!
# Reduction to finite linear equations on relations

Fix a finite set of permitted lower-rank responses at each integral. There
need be no common bound on their dimensions and no compatibility between
solutions on different finite lists of relations.
-/
noncomputable section
namespace PeriodFactor.Numbers
open MvPolynomial IntegralVariation
variable {σ Y : Type}

/-- Finite linear choices for the first variation of every integral. -/
structure Responses (y : σ → P) (Y : Type) where
  rank : IntegralLabel → ℕ
  support : IntegralLabel → Finset Y
  term : IntegralLabel → Y → Symbols σ
  lower : ∀ g, ∀ i ∈ support g, realize y (term g i) ∈ Algebra.adjoin k
    (values y '' {j | IntegralVariation.degree rank j < rank g + 2})

namespace Responses
variable {y : σ → P} (R : Responses y Y)

def choice (f : Y → k) (g : IntegralLabel) : Symbols σ :=
  ∑ i ∈ R.support g, f i • R.term g i

theorem choice_lower (f : Y → k) (g : IntegralLabel) :
    realize y (R.choice f g) ∈ Algebra.adjoin k
      (values y '' {j | IntegralVariation.degree R.rank j < R.rank g + 2}) := by
  rw [choice,map_sum]
  refine Subalgebra.sum_mem _ fun i hi => ?_
  rw [Algebra.smul_def,map_mul,AlgHom.commutes]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (R.lower g i hi)

def Equation (u : (Y → k) → k) : Prop :=
  ∃ l : Y →₀ k, ∃ b : k, ∀ f, u f = Finsupp.linearCombination k f l + b

theorem eqn_add {u v : (Y → k) → k} (hu : Equation u) (hv : Equation v) :
    Equation (fun f => u f + v f) := by
  obtain ⟨l,b,hb⟩ := hu
  obtain ⟨m,c,hc⟩ := hv
  exact ⟨l+m,b+c,fun f => by dsimp only; rw [hb,hc,map_add,add_add_add_comm]⟩

theorem eqn_const (b : k) : Equation (Y := Y) (fun _ => b) :=
  ⟨0,b,by simp⟩

theorem choice_eqn (g : IntegralLabel) (L : Module.Dual k (Symbols σ)) :
    Equation (fun f => L (R.choice f g)) := by
  refine ⟨∑ i ∈ R.support g, Finsupp.single i (L (R.term g i)),0,fun f => ?_⟩
  dsimp only
  rw [choice,map_sum,map_sum,add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Finsupp.linearCombination_single,smul_eq_mul,smul_eq_mul,mul_comm]

theorem symbol (i : Label σ) (L : Module.Dual k (Symbols σ)) :
    Equation (fun f => L (differentiate (R.choice f) (X i))) := by
  simp only [differentiate,mkDerivation_X]
  rcases i with i | (j|g)
  · exact eqn_const (L 0)
  · exact eqn_const (L (j.elim 0 (fun i => X (Sum.inl i))))
  · exact R.choice_eqn g L

theorem scalar_equation (F : Symbols σ) (L : Module.Dual k (Symbols σ)) :
    Equation (fun f => L (differentiate (R.choice f) F)) := by
  induction F using MvPolynomial.induction_on generalizing L with
  | C c =>
    simp only [← MvPolynomial.algebraMap_eq,Derivation.map_algebraMap]
    exact eqn_const _
  | add u v hu hv =>
    simp only [map_add]
    exact eqn_add (hu L) (hv L)
  | mul_X p i hp =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add]
    exact eqn_add (R.symbol i (L.comp (LinearMap.mul k (Symbols σ) p)))
      (hp (L.comp (LinearMap.mul k (Symbols σ) (X i))))

abbrev Relation (y : σ → P) := {F : Symbols σ // realize y F = 0}

/-- Each finite list can use its own choices of all coefficients. -/
def FiniteSolvable : Prop :=
  ∀ s : Finset (Relation y), ∃ f : Y → k, ∀ F ∈ s,
    realize y (differentiate (R.choice f) F.val) = 0

end Responses
end PeriodFactor.Numbers
