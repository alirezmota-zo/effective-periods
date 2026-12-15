import HoffmanBridge
import PeriodBridge
import ComparisonBridge

/-! # Application in the source period algebra, keeping arithmetic inputs visible -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman (PiOddIndependent)

abbrev AlgebraKZ := OAI.NumberTheory.Transcendence.KZ.periodRing

def FinitePieces (S : Subalgebra k ℂ) : Prop :=
  ∀ a b c : S, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (A : (Matrix ι ι ℂ)ˣ) (G : Subgroup (Matrix ι ι ℂ)ˣ),
    zClosureOver k {A} = {B : (Matrix ι ι ℂ)ˣ | A⁻¹ * B ∈ G} ∧
    (∀ l, flat (A⁻¹).val l ∈ S) ∧
    Nonempty (Piece (A⁻¹).val G blockEight) ∧
    ∀ w ∈ ({a,b,c} : Set S), (w:ℂ) ∈ Algebra.adjoin k (Set.range (flat (A⁻¹).val))

theorem pieces_iff : FinitePieces AlgebraKZ ↔ PieceCover := by
  rw [show AlgebraKZ = P from exact_ring]
  simp only [FinitePieces,PieceCover,comparison_iff]

def PrimeValue (S : Subalgebra k ℂ) (v : ℂ) : Prop :=
  ∃ a : S, (a : ℂ) = v ∧ Prime a

theorem source_zeta_primes (H : PiOddIndependent) (V : FinitePieces AlgebraKZ) :
    PrimeValue AlgebraKZ (riemannZeta 3) ∧ PrimeValue AlgebraKZ (riemannZeta 5) ∧
    PrimeValue AlgebraKZ (zeta35 : ℂ) := by
  have he : AlgebraicIndependent k (fun i : Option ℕ =>
      i.elim (Real.pi : ℂ) (fun n => riemannZeta (2*n+3))) := by
    unfold PiOddIndependent at H
    convert H using 1
    funext i
    cases i <;> rfl
  obtain ⟨x,y,z⟩ := (pieces_iff.mp V).ternary.primes (odd_lower he).1 (odd_lower he).2
  rw [show AlgebraKZ = P from exact_ring]
  exact ⟨⟨zetaThree,rfl,x⟩,⟨zetaFive,coe_zetaFive,y⟩,⟨zeta35,rfl,z⟩⟩

theorem source_log_prime (L : PairCover tau logTwo) (R : HasRealPair tau logTwo) :
    PrimeValue AlgebraKZ (Real.log 2 : ℂ) := by
  rw [show AlgebraKZ = P from exact_ring]
  exact ⟨logTwo,by rw [coe_logTwo,Complex.ofReal_log (by norm_num),Complex.ofReal_ofNat],
    logTwo_prime_real L R⟩

end NumericalBridge
#check NumericalBridge.pieces_iff
#print axioms NumericalBridge.pieces_iff
#check NumericalBridge.source_zeta_primes
#print axioms NumericalBridge.source_zeta_primes
#check NumericalBridge.source_log_prime
#print axioms NumericalBridge.source_log_prime
