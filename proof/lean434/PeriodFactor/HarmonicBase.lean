import PeriodFactor.Admissible
import PeriodFactor.Double

/-! Finite nested harmonic sums. The largest variable is written first.
A w n is the sum with largest denominator exactly n. -/
noncomputable section
namespace PeriodFactor.Harmonic
open Finset Filter Topology

def A : List ℕ → ℕ → ℝ
  | [], n => if n = 0 then 1 else 0
  | a :: w, n => (∑ i ∈ range n, A w i) / (n:ℝ)^a

def H (w : List ℕ) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), A w i

def Z (w : List ℕ) : ℝ := ∑' n, A w n

def Adm (w : List ℕ) : Prop :=
  (∀ a ∈ w, 0 < a) ∧ (∀ a v, w = a::v → 1 < a)

@[simp] theorem A_zero (a : ℕ) (w : List ℕ) : A (a::w) 0 = 0 := by simp [A]

theorem A_succ (a : ℕ) (w : List ℕ) (n : ℕ) :
    A (a::w) (n+1) = H w n / (n+1:ℝ)^a := by simp [A,H]

@[simp] theorem H_nil (n : ℕ) : H [] n = 1 := by simp [H,A]

theorem H_succ (w : List ℕ) (n : ℕ) : H w (n+1) = H w n + A w (n+1) :=
  sum_range_succ _ _

theorem A_nonneg (w : List ℕ) (n : ℕ) : 0 ≤ A w n := by
  induction w generalizing n with
  | nil => simp [A]; split <;> simp
  | cons a w ih => rw [A]; exact div_nonneg (sum_nonneg fun i _ => ih i) (by positivity)

theorem H_nonneg (w : List ℕ) (n : ℕ) : 0 ≤ H w n :=
  sum_nonneg fun i _ => A_nonneg w i

def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), f i * g (n-i)

def tri (u v : List ℕ) (N : ℕ) : ℝ := ∑ n ∈ range (N+1), conv (A u) (A v) n

def stuffStep (a : ℕ) (u : List ℕ) (tail : List ℕ → List (List ℕ)) :
    List ℕ → List (List ℕ)
  | [] => [a::u]
  | b::v => (tail (b::v)).map (a::·) ++ (stuffStep a u tail v).map (b::·) ++
             (tail v).map ((a+b)::·)

def stuff : List ℕ → List ℕ → List (List ℕ)
  | [] => fun v => [v]
  | a::u => stuffStep a u (stuff u)

end PeriodFactor.Harmonic
