import Depth
import OAI.NumberTheory.Transcendence.Curves.Integrals.Shuffle

/-! # Counting the insertions of one x in a word containing one y

Use x = false and y = true. The upstream shuffle sum counts all
interleavings, including those giving equal words.
-/
noncomputable section
namespace NumericalBridge.Depth
open PeriodFactor.Numbers PeriodFactor.Harmonic
open OAI.NumberTheory.Transcendence.Curves

structure ShuffleSeed (A : List Bool → ℂ) : Prop where
  unit : A [] = 1
  zero : A [false] = 0
  axis (p : ℕ) (hp : 0 < p) : A (List.replicate p false ++ [true]) = -(Z [p+1] : ℂ)
  W : A [false,false,false,false,true,false,false,true] = (zeta35 : ℂ)
  shuffle (w : List Bool) : shuffleSum A [false] w = A [false] * A w

theorem insert_pure (A : List Bool → ℂ) (p : ℕ) :
    shuffleSum A [false] (List.replicate p false) =
    ((p:ℂ)+1) * A (List.replicate (p+1) false) := by
  have e := shuffleSum_replicate A false 1 p
  rw [Nat.one_add p,Nat.choose_one_right,nsmul_eq_mul,Nat.cast_succ,
    List.replicate_one] at e
  exact e

theorem insert_single (A : List Bool → ℂ) (p q : ℕ) :
    shuffleSum A [false] (List.replicate p false ++ true :: List.replicate q false) =
      ((p:ℂ)+1) * A (List.replicate (p+1) false ++ true :: List.replicate q false) +
      ((q:ℂ)+1) * A (List.replicate p false ++ true :: List.replicate (q+1) false) := by
  induction p generalizing A with
  | zero =>
    rw [List.replicate_zero,List.nil_append,shuffleSum_cons_cons,
      shuffleSum_nil_left,insert_pure]
    simp
  | succ p ih =>
    rw [List.replicate_succ,List.cons_append,shuffleSum_cons_cons,
      shuffleSum_nil_left,ih]
    simp only [List.replicate_succ,List.cons_append,Nat.cast_succ]
    ring

namespace ShuffleSeed
variable {A : List Bool → ℂ}

theorem of_isShuffle (h : IsShuffle A) (zero : A [false] = 0)
    (axis : ∀ p : ℕ, 0 < p → A (List.replicate p false ++ [true]) = -(Z [p+1] : ℂ))
    (W : A [false,false,false,false,true,false,false,true] = (zeta35 : ℂ)) :
    ShuffleSeed A :=
  ⟨h.nil,zero,axis,W,h.shuffle [false]⟩

theorem pure (h : ShuffleSeed A) (p : ℕ) : A (List.replicate (p+1) false) = 0 := by
  have e := h.shuffle (List.replicate p false)
  rw [insert_pure,h.zero,zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (Nat.cast_add_one_ne_zero p)

theorem single (h : ShuffleSeed A) :
    Single (fun p q => A (List.replicate p false ++ true :: List.replicate q false)) where
  axis := h.axis
  shuffle p q := by
    have e := h.shuffle (List.replicate p false ++ true :: List.replicate q false)
    rw [insert_single,h.zero,zero_mul] at e
    exact e

end ShuffleSeed
end NumericalBridge.Depth

#check NumericalBridge.Depth.ShuffleSeed.single
#print axioms NumericalBridge.Depth.ShuffleSeed.single
#print axioms NumericalBridge.Depth.ShuffleSeed.pure
