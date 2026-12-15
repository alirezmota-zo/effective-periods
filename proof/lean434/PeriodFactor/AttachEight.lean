import PeriodFactor.LocalEight
import Mathlib.Data.Matrix.Block

/-!
# Attaching the weight-eight factor

A comparison matrix enlarged by the numerical three-dimensional block
still contains every element of the old entry algebra. For a block
diagonal doubling the three required rows can be read without imposing
any condition on the remaining block.
-/

noncomputable section
namespace PeriodFactor.Numbers
open ComplexConjugate FiniteMotion Matrix LocalEight
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1400000

theorem blockEight_mem (i j : Fin 3) : blockEight i j ∈ P := by
  fin_cases i <;> fin_cases j
  · exact P.pow_mem tau.property 8
  · exact P.zero_mem
  · exact P.zero_mem
  · exact P.mul_mem (P.pow_mem tau.property 5) zetaThree.property
  · exact P.pow_mem tau.property 5
  · exact P.zero_mem
  · exact cornerEight.property
  · exact zetaFive.property
  · exact P.one_mem

theorem eight_effective {ι : Type} {B : Matrix ι ι ℂ} (h : ∀ l, flat B l ∈ P) :
    ∀ l, flat (fromBlocks B 0 0 blockEight) l ∈ P := by
  rintro ⟨i|i,j|j⟩
  · exact h (i,j)
  · exact P.zero_mem
  · exact P.zero_mem
  · exact blockEight_mem i j

theorem eight_lower {ι : Type} [DecidableEq ι] (B : Matrix ι ι ℂ) :
    ThreeRows (fromBlocks B 0 0 blockEight) (.inr 0) (.inr 1) (.inr 2) := by
  refine ⟨?_,?_,?_⟩ <;> rintro (l|l)
  all_goals first | (simp; done) | (fin_cases l <;> rfl)

theorem eight_rows {ι : Type} [Fintype ι] (B u : Matrix ι ι ℂ) :
    rows Sum.inr (fromBlocks u 0 0 (leftEight 2) * fromBlocks B 0 0 blockEight) =
      leftEight 2 * rows Sum.inr (fromBlocks B 0 0 blockEight) := by
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
  ext a l
  rcases l with l|l
  · simp [rows, Matrix.mul_apply]
  · rfl

theorem eight_attach {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    {G : Subgroup (Matrix (ι ⊕ Fin 3) (ι ⊕ Fin 3) ℂ)ˣ}
    (O : MatrixOrbit k (fromBlocks B 0 0 blockEight) G) (h : ∀ l, flat B l ∈ P)
    (p q : G) (bar : (q.val : Matrix (ι ⊕ Fin 3) (ι ⊕ Fin 3) ℂ) =
      (p.val : Matrix (ι ⊕ Fin 3) (ι ⊕ Fin 3) ℂ).map conj)
    (u : Matrix ι ι ℂ)
    (hp : (p.val : Matrix (ι ⊕ Fin 3) (ι ⊕ Fin 3) ℂ) = fromBlocks u 0 0 (leftEight 2)) :
    ∃ F : EightBlock,
      Algebra.adjoin k (Set.range (flat B)) ≤ Algebra.adjoin k (Set.range (flat F.B)) := by
  let F : EightBlock := {
    ix := ι ⊕ Fin 3
    B := fromBlocks B 0 0 blockEight
    G := G
    O := O
    effective := eight_effective h
    e := ⟨Sum.inr,Sum.inr_injective⟩
    triangular := eight_lower B
    block := rfl
    p := p
    q := q
    bar := bar
    hodge := by rw [hp]; exact eight_rows B u }
  refine ⟨F,Algebra.adjoin_mono ?_⟩
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact ⟨(Sum.inl i,Sum.inl j),rfl⟩

end PeriodFactor.Numbers
