import PeriodFactor.GradedPart
import PeriodFactor.TangentTest

/-!
# Producing simultaneous translations from individual polynomial paths

Weight s in the indexing convention below means degree s + 1. Only the
single paths need to be tested on the generators. Finite combinations are
used internally to obtain the independent coordinate directions.
-/

noncomputable section
namespace PeriodFactor.Moving.Grading
open Polynomial
variable {k A σ I : Type*} [Field k] [CommRing A] [Algebra k A]

def response (G : Grading k A) (T : I → A →ₐ[k] A[X]) (s : ℕ) (a : A) :
    (I →₀ k) →ₗ[k] A := (G.directions (s+1) T).flip a

structure Probes (G : Grading k A) (T : I → A →ₐ[k] A[X]) (y : σ → A) (τ : A) where
  w : σ → ℕ
  f : ∀ s, Fiber w s → ((I →₀ k) →ₗ[k] k)
  grade : G.H τ = monomial 1 τ
  one : ∀ i a, (T i a).eval 1 = a
  tate : ∀ i, T i τ = monomial 1 τ
  degree : ∀ j, (G.H (y j)).natDegree ≤ w j + 1
  finite : ∀ s a, FiniteDimensional k (LinearMap.range (G.response T s a))
  stable : ∀ s j i, G.part (s+1) (tangent (T i)) (y j) ∈ Algebra.adjoin k (insert τ (Set.range y))
  scalar : ∀ s (j : Fiber w s) i, G.part (s+1) (tangent (T i)) (y j) =
    algebraMap k A (f s j (Finsupp.single i 1))
  detects : ∀ s (c : Fiber w s →₀ k), c ≠ 0 →
    ∃ i, ∑ j ∈ c.support, c j * f s j (Finsupp.single i 1) ≠ 0

variable {G : Grading k A} {T : I → A →ₐ[k] A[X]} {y : σ → A} {τ : A} (P : Probes G T y τ)

theorem response_single (s : ℕ) (a : A) (i : I) :
    G.response T s a (Finsupp.single i 1) = G.part (s+1) (tangent (T i)) a :=
  LinearMap.congr_fun (G.directions_single (s+1) T i) a

def Probes.test : Test k (I →₀ k) y τ where
  w := P.w
  rank a := (G.H a).natDegree
  r := G.response T
  f := P.f
  finite := P.finite
  add s a b v := map_add (G.directions (s+1) T v) a b
  mul s a b v := G.directions_mul (s+1) T P.one v a b
  drop s a v hn := by
    have h := G.directions_bound (s+1) T v a hn
    change (G.H (G.directions (s+1) T v a)).natDegree < (G.H a).natDegree ∧
      s ≤ (G.H a).natDegree
    omega
  tate s v := G.directions_tau P.grade (s+1) (Nat.succ_pos _) T P.tate v
  lower s j v h := by
    by_contra hn
    have := G.directions_bound (s+1) T v (y j) hn
    have := P.degree j
    omega
  stable s j v := by
    let S := Algebra.adjoin k (insert τ (Set.range y))
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact S.zero_mem
    | add x z hx hz => rw [map_add]; exact S.add_mem hx hz
    | single i c =>
      rw [← Finsupp.smul_single_one,map_smul,response_single]
      exact S.smul_mem (P.stable s j i) c
  scalar s j v := by
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero,map_zero]
    | add x z hx hz => rw [map_add,hx,hz,map_add,map_add]
    | single i c =>
      rw [← Finsupp.smul_single_one,map_smul,response_single,P.scalar,map_smul,
        smul_eq_mul,map_mul,Algebra.smul_def]
  detects s c hn := by
    obtain ⟨i,hi⟩ := P.detects s c hn
    exact ⟨Finsupp.single i 1,hi⟩

include P in
theorem Probes.pencil [Algebra ℚ A] [Algebra ℚ k] [Algebra.IsSeparable ℚ k] [Nontrivial A] :
    Nonempty (Pencil y τ) := P.test.pencil

end PeriodFactor.Moving.Grading
