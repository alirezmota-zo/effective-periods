import Simultaneous
import StageTarget

/-! # A common doubling on a countable list, respecting every marked weight -/
noncomputable section
namespace NumericalBridge.Projectors
open Matrix PeriodFactor.Numbers ReflectionPoint Frame
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def grid (w : ι → ℕ) : Split ι (Finset.univ.image w) where
  P i := diagonal fun a => if w a = i then 1 else 0
  complete := by
    ext a b
    by_cases h : a = b
    · subst b
      simp [Matrix.sum_apply]
    simp [Matrix.sum_apply,h]
  ortho i _ j _ := by
    rw [diagonal_mul_diagonal]
    by_cases e : i = j
    · subst j
      simp only [if_true]
      congr 1
      funext a
      split <;> simp
    rw [if_neg e]
    ext a b
    by_cases ha : w a = i
    · simp [diagonal_apply,ha,e]
    simp [diagonal_apply,ha]

theorem grid_fixed (w : ι → ℕ) (σ : ℂ ≃ₐ[k] ℂ) : (grid w).map σ = grid w := by
  have he : ((grid w).map σ).P = (grid w).P := by
    funext i
    ext a b
    simp only [Split.map,grid,Matrix.map_apply,diagonal_apply]
    split_ifs <;> simp
  exact (show ∀ X Y : Split ι (Finset.univ.image w), X.P = Y.P → X = Y by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ e
    cases e; rfl) _ _ he

theorem grid_mu (w : ι → ℕ) (t : ℂ) :
    (grid w).mu t = diagonal fun i => t^w i := by
  ext a b
  by_cases ha : a = b
  · subst b
    simp [Split.mu,grid,Matrix.sum_apply]
  simp [Split.mu,grid,Matrix.sum_apply,ha]

variable {V : ℕ → Frame} {s : ℕ → Finset ℕ}
structure Solution (A : Data V s) where
  q : ∀ n, (V n).Mot
  pair : ∀ n m (E : Matrix (V n).ι (V m).ι ℂ), Defined E →
    Along E (A.D n) (A.D m) →
    Inter E ((q n).val.map (algebraMap k ℂ)) ((q m).val.map (algebraMap k ℂ))
  mark : ∀ n {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℕ)
    (E : Matrix (V n).ι ι ℂ), Defined E → Along E (A.D n) (grid w) →
    Inter E ((q n).val.map (algebraMap k ℂ)) ((Frame.diag w).map (algebraMap k ℂ))
  conjugate : ∀ n, ∃ U, Right (V n).B (V n).X.group U ∧ IsUnit U ∧
    (q n).val.map (algebraMap k ℂ) = U * (A.D n).mu 2 * U⁻¹

theorem Data.solve (A : Data V s) : Nonempty (Solution A) := by
  obtain ⟨q,hq⟩ := A.descend
  refine ⟨⟨q,?_,?_,?_⟩⟩
  · intro n m E hd he
    obtain ⟨B,h,hB⟩ := hq (max n m)
    rw [← hB n (le_max_left _ _),← hB m (le_max_right _ _)]
    exact h.pair n m E hd he 2 (by norm_num)
  · intro n J _ _ w E hd he
    obtain ⟨B,h,hB⟩ := hq n
    rw [← hB n le_rfl]
    have hf := h.fixed n _ E (grid_fixed w) hd he 2 (by norm_num)
    rw [grid_mu] at hf
    simp only [Frame.diag,diagonal_map (map_zero _),map_pow,map_ofNat]
    exact hf
  intro n
  obtain ⟨B,h,hB⟩ := hq n
  obtain ⟨U,hr,hu,he⟩ := h.conjugate n
  exact ⟨U,hr,hu,(hB n le_rfl).symm.trans (he 2)⟩

end NumericalBridge.Projectors
#print axioms NumericalBridge.Projectors.Data.solve
