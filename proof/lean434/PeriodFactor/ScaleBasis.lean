import PeriodFactor.FiniteMotion

/-!
# Polynomial relations in a basis of scaling directions

A right inverse recovers every original entry as a linear combination of
the new ones. Substitution then transports the polynomial relations.
-/

noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype ι]

theorem move_mem {A : Subalgebra k K} {b : ι → K} (hb : ∀ a, b a ∈ A)
    (L : Matrix ι ι k) (j : ι) : move b L j ∈ A :=
  A.sum_mem fun a _ => A.mul_mem (hb a) (A.algebraMap_mem _)

variable [DecidableEq ι]

theorem scale_basis (b : ι → K) (M L R : Matrix ι ι k) (w : ι → ℕ) (i : ι)
    (hm : Preserves b M) (hl : L * R = 1)
    (he : ∀ a j, (M * L) a j = L a j * (2 : k) ^ (w j))
    (hi : ∀ a, L a i = if a = i then 1 else 0) :
    Algebra.adjoin k (Set.range (move b L)) = Algebra.adjoin k (Set.range b) ∧
    move b L i = b i ∧
    ∀ p : MvPolynomial ι k, aeval (move b L) p = 0 →
      aeval (fun j => move b L j * (2 : K) ^ (w j)) p = 0 := by
  refine ⟨le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_), ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact move_mem (fun a => Algebra.subset_adjoin (Set.mem_range_self a)) L j
  · rintro _ ⟨j, rfl⟩
    have h : move (move b L) R = b := by rw [← move_mul, hl, move_one]
    have ha (a) : move b L a ∈ Algebra.adjoin k (Set.range (move b L)) :=
      Algebra.subset_adjoin (Set.mem_range_self a)
    have hr := move_mem ha R j
    rw [h] at hr
    exact hr
  · simp [move, hi]
  · intro p hp
    have e : (fun j => move b L j * (2 : K) ^ (w j)) = move b (M * L) := by
      funext j
      simp only [move, he, map_mul, map_pow, map_ofNat, Finset.sum_mul, mul_assoc]
    rw [e, move_mul, ← eval_move]
    rw [← eval_move] at hp
    exact hm _ hp

end PeriodFactor.FiniteMotion
