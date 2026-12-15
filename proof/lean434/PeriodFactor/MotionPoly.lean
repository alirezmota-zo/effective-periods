import PeriodFactor.ExpOrbit
import PeriodFactor.ExpAlgebra
import PeriodFactor.FiniteMotion
import PeriodFactor.Ideal

/-!
# Polynomial observations of linear motion

An invertible matrix over an algebraically closed field of characteristic
zero gives exponential polynomial sequences for all entries of its powers.
Their expansions extend to the coefficient algebra, and then to polynomial
observations of an arbitrary tuple in that algebra.
-/

namespace PeriodFactor.FiniteMotion
open Polynomial
noncomputable section

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

private theorem exists_sum {J : Type*} (s : Finset J) (f : J → ℕ → A)
    (h : ∀ i, ∃ q : A[X], ExpPoly k (f i) q) :
    ∃ q : A[X], ExpPoly k (fun n => ∑ i ∈ s, f i n) q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨C 0, by simpa using ExpPoly.const k (0 : A)⟩
  | insert i s hi ih =>
    obtain ⟨p,hp⟩ := h i
    obtain ⟨q,hq⟩ := ih
    exact ⟨p+q,by simpa only [Finset.sum_insert hi] using hp.add hq⟩

variable {ι : Type*} [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι k}

theorem entry (A : Type*) [CommRing A] [Algebra k A] (hM : IsUnit M) (i j : ι) :
    ∃ q : A[X], ExpPoly k (fun n => algebraMap k A ((M ^ n) i j)) q := by
  obtain ⟨s,p,hp⟩ := ExpOrbit.matrix M hM i j
  have he (n : ℕ) : algebraMap k A ((M ^ n) i j) =
      ∑ u ∈ s, algebraMap k A (u : k) ^ n * ((p u).map (algebraMap k A)).eval (n : A) := by
    rw [hp,map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul,map_pow,← Polynomial.eval_map_apply,map_natCast]
  simp_rw [he]
  exact exists_sum s (fun u n => algebraMap k A (u : k) ^ n *
    ((p u).map (algebraMap k A)).eval (n : A)) fun u => ⟨_,ExpPoly.basic u _⟩

theorem coordinate (b : ι → A) (hM : IsUnit M) (i : ι) :
    ∃ q : A[X], ExpPoly k (fun n => move b (M ^ n) i) q := by
  refine exists_sum Finset.univ (fun j n => b j * algebraMap k A ((M ^ n) j i)) ?_
  intro j
  obtain ⟨q,hq⟩ := entry A hM j i
  exact ⟨_,(ExpPoly.const k (b j)).mul hq⟩

/-- Existence of the polynomial part for any polynomial observation along
the entire forward orbit, including the initial tuple. -/
theorem observable (b : ι → A) (hM : IsUnit M) (p : MvPolynomial ι k) :
    ∃ q : Polynomial A, ExpPoly k (fun n => MvPolynomial.aeval (move b (M ^ n)) p) q := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact ⟨_,ExpPoly.const k _⟩
  | add p r ih jh =>
    obtain ⟨_,hp⟩ := ih
    obtain ⟨_,hr⟩ := jh
    simp only [map_add]
    exact ⟨_,hp.add hr⟩
  | mul_X p i ih =>
    obtain ⟨_,hp⟩ := ih
    obtain ⟨_,hi⟩ := coordinate b hM i
    simp only [map_mul,MvPolynomial.aeval_X]
    exact ⟨_,hp.mul hi⟩

end
end PeriodFactor.FiniteMotion
