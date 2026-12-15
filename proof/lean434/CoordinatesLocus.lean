import PeriodFactor.KOrbit
import PeriodFactor.ConjugateClosure
import ClosedBridge

/-! # Descent from the complex conjugacy locus to all complex points -/
noncomputable section
namespace NumericalBridge
open PeriodFactor PeriodFactor.Numbers PeriodFactor.FiniteMotion MvPolynomial
open OAI.NumberTheory.Transcendence.Groups

section
variable {F E σ : Type*} [Field F] [Field E] [Algebra F E]

/-- Expand a polynomial in finitely many members of a vector space basis of E. -/
private theorem expand {β : Type*} (b : Module.Basis β F E) (f : MvPolynomial σ E) :
    ∃ (s : Finset β) (c : β → MvPolynomial σ F),
      f = ∑ i ∈ s, C (b i) * map (algebraMap F E) (c i) := by
  classical
  let s := f.support.biUnion fun m => (b.repr (f.coeff m)).support
  let c (i : β) : MvPolynomial σ F :=
    AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (b.coord i) (map_zero _) f.coeff)
  refine ⟨s, c, ?_⟩
  ext m
  have hs : (b.repr (f.coeff m)).support ⊆ s := by
    by_cases hm : m ∈ f.support
    · exact fun i hi => Finset.mem_biUnion.mpr ⟨m, hm, hi⟩
    · rw [notMem_support_iff.mp hm, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  rw [coeff_sum]
  refine (b.linearCombination_repr (f.coeff m)).symm.trans ?_
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs (fun i a => a • b i)
    (fun i _ => zero_smul _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  rfl

end

theorem conjugate_locus {ι : Type*} {b a : ι → ℂ}
    (ha : ∀ p : MvPolynomial ι k, aeval b p = 0 → aeval a p = 0)
    (p : MvPolynomial ι ℂ) (h : ∀ σ : ℂ ≃ₐ[k] ℂ, aeval (σ ∘ b) p = 0) :
    aeval a p = 0 := by
  let e := Module.Free.chooseBasis k ℂ
  obtain ⟨s,f,rfl⟩ := expand e p
  have h0 : ∀ i ∈ s, aeval b (f i) = 0 := by
    apply aut_columns e.linearIndependent s (fun i => aeval b (f i))
    intro σ
    refine Eq.trans ?_ (h σ)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, Algebra.algebraMap_self_apply, aeval_map_algebraMap]
    exact congrArg (e i * ·) (comp_aeval_apply b σ.toAlgHom (f i))
  rw [map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [map_mul, aeval_map_algebraMap, ha _ (h0 i hi),
    mul_zero]


variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => (Matrix ι ι ℂ)ˣ

theorem gl_twist (σ : GalC) (A : M) : glEntries (twist σ A) = σ ∘ glEntries A := by
  funext ⟨b,i,j⟩
  cases b <;> rfl

theorem pull_eval (A : M) (p : MvPolynomial (Bool × ι × ι) ℂ) :
    aeval (fun l => fun g : M => glEntries g l) p A =
      aeval (glEntries A) p := by
  let e := Pi.evalAlgHom ℂ (fun _ : M => ℂ) A
  change e (aeval _ p) = _
  rw [comp_aeval_apply]
  rfl

theorem gl_locus (A B : M) :
    (∀ p : MvPolynomial (Bool × ι × ι) ℂ,
      (∀ σ : GalC, Fixes σ k → aeval (glEntries (twist σ A)) p = 0) →
        aeval (glEntries B) p = 0) ↔
    (∀ q : MvPolynomial (Bool × ι × ι) k, aeval (glEntries A) q = 0 →
      aeval (glEntries B) q = 0) := by
  constructor
  · intro h q hq
    rw [← aeval_map_algebraMap ℂ]
    apply h
    intro σ hσ
    rw [gl_twist,aeval_map_algebraMap]
    let s : ℂ ≃ₐ[k] ℂ := { σ with commutes' := hσ }
    have e := congrArg s.toAlgHom hq
    rw [comp_aeval_apply,map_zero] at e
    exact e
  · intro h p hp
    apply conjugate_locus h
    intro σ
    have e := hp σ.toRingEquiv σ.commutes
    rw [gl_twist] at e
    exact e
end NumericalBridge
