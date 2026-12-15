import PeriodFactor.Reduction

/-!
# Finite obstructions for the three named numerical periods

The admissible responses are fixed before quantifying over finite lists.
Neither the generation of a mixed Tate algebra nor a CM calculation occurs
in these statements.
-/
noncomputable section
namespace PeriodFactor.Numbers
open IntegralVariation

def three : Fin 3 → P := ![zetaThree,zeta35,logTwo]

theorem named_three : Named three :=
  ⟨⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩⟩

variable {Y : Type} (R : Responses three Y)

/-- Exact specialization to the numerical constants in the target. -/
theorem three_primes (hs : R.FiniteSolvable) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo :=
  primes_of_finite_relations R hs named_three

/-- Failure of any of the three primality claims forces a finite inconsistent
set of derivative conditions for each prescribed system of responses. -/
theorem finite_obstruction
    (h : ¬ Prime zetaThree ∨ ¬ Prime zeta35 ∨ ¬ Prime logTwo) :
    ∃ s : Finset (Responses.Relation three), ∀ f : Y → k, ∃ F ∈ s,
      realize three (differentiate (R.choice f) F.val) ≠ 0 := by
  have hn : ¬ R.FiniteSolvable := by
    intro hs
    obtain ⟨h₁,h₂,h₃⟩ := three_primes R hs
    exact h.elim (· h₁) (fun h' => h'.elim (· h₂) (· h₃))
  unfold Responses.FiniteSolvable at hn
  push Not at hn
  exact hn

end PeriodFactor.Numbers
