import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Exponential polynomials along an invertible linear orbit

For a generalized eigenvector, the binomial formula truncates at the
nilpotence order. The falling factorials interpolate the binomial
coefficients even when the exponent is smaller than this order. Finite
dimensionality and algebraic closedness enter only to span the space by
generalized eigenvectors. Injectivity excludes the zero eigenvalue.
-/

noncomputable section
namespace PeriodFactor.ExpOrbit
open Polynomial Finset

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem binomial_eval [CharZero k] (n m : ℕ) :
    (C (m.factorial : k)⁻¹ * descPochhammer k m).eval (n : k) = (n.choose m : k) := by
  rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),one_mul]

theorem binomial_sum (N : Module.End k V) (t : k) (x : V) (L : V →ₗ[k] k) (n : ℕ) :
    L (((N + t • (1 : Module.End k V))^n) x) =
      ∑ m ∈ range (n+1), (n.choose m : k) * t^(n-m) * L ((N^m) x) := by
  rw [Commute.add_pow ((Commute.one_right N).smul_right t),LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Module.End.mul_apply,Module.End.mul_apply,Module.End.natCast_apply,smul_pow,
    one_pow,LinearMap.smul_apply,Module.End.one_apply,map_smul,map_nsmul,
    map_smul,map_nsmul,smul_eq_mul,nsmul_eq_mul]
  ring

theorem truncated_sum (N : Module.End k V) (t : k) (x : V) (L : V →ₗ[k] k)
    (r : ℕ) (hr : (N^r) x = 0) (n : ℕ) :
    L (((N + t • (1 : Module.End k V))^n) x) =
      ∑ m ∈ range r, (n.choose m : k) * t^(n-m) * L ((N^m) x) := by
  rw [binomial_sum]
  rcases le_total (n+1) r with h|h
  · refine sum_subset (range_mono h) fun m _ hm => ?_
    have hnm := Nat.lt_of_succ_le (Nat.le_of_not_lt (mt mem_range.mpr hm))
    rw [Nat.choose_eq_zero_of_lt hnm,Nat.cast_zero,zero_mul,zero_mul]
  · refine (sum_subset (range_mono h) ?_).symm
    intro m _ hm
    have hrm := Nat.le_of_not_lt (mt mem_range.mpr hm)
    rw [← pow_sub_mul_pow N hrm,Module.End.mul_apply,hr,map_zero,map_zero,mul_zero]

theorem generalized [CharZero k] (f : Module.End k V) (t : kˣ) (x : V)
    (hx : x ∈ f.maxGenEigenspace (t : k)) (L : V →ₗ[k] k) :
    ∃ p : Polynomial k, ∀ n : ℕ, L ((f^n) x) = (t : k)^n * p.eval (n : k) := by
  let N := f - (t : k) • (1 : Module.End k V)
  obtain ⟨r,hr⟩ := (f.mem_maxGenEigenspace _ _).mp hx
  refine ⟨∑ m ∈ range r, C (((t : k)^m)⁻¹ * L ((N^m) x)) *
    (C (m.factorial : k)⁻¹ * descPochhammer k m),fun n => ?_⟩
  have h := truncated_sum N (t : k) x L r hr n
  rw [show N + (t : k) • (1 : Module.End k V) = f from sub_add_cancel _ _] at h
  rw [h,eval_finset_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_mul,eval_C,binomial_eval]
  by_cases hm : m ≤ n
  · rw [pow_sub₀ _ t.ne_zero hm]
    ring
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)]

theorem nonzero_span [IsAlgClosed k] [FiniteDimensional k V]
    (f : Module.End k V) (hf : Function.Injective f) :
    (⨆ u : kˣ, f.maxGenEigenspace (u : k)) = ⊤ := by
  apply top_unique
  rw [← f.iSup_maxGenEigenspace_eq_top]
  apply iSup_le
  intro t
  by_cases ht : t = 0
  · subst t
    intro x hx
    obtain ⟨n,hn⟩ := (f.mem_maxGenEigenspace 0 x).mp hx
    rw [zero_smul,sub_zero] at hn
    have hi : Function.Injective (f^n) := by
      rw [Module.End.coe_pow]
      exact hf.iterate n
    rw [hi (hn.trans (map_zero _).symm)]
    exact Submodule.zero_mem _
  · exact le_iSup (fun u : kˣ => f.maxGenEigenspace (u : k)) (Units.mk0 t ht)

/-- Every linear observation of an invertible orbit has an expansion
valid for all nonnegative exponents, including exponent zero. -/
theorem expansion [IsAlgClosed k] [CharZero k] [FiniteDimensional k V]
    (f : Module.End k V) (hf : Function.Injective f) (x : V) (L : V →ₗ[k] k) :
    ∃ (s : Finset kˣ) (p : kˣ → Polynomial k),
      ∀ n : ℕ, L ((f ^ n) x) = ∑ u ∈ s, (u : k) ^ n * (p u).eval (n : k) := by
  have hx : x ∈ ⨆ u : kˣ, f.maxGenEigenspace (u : k) := by
    rw [nonzero_span f hf]
    exact Submodule.mem_top
  obtain ⟨v,hv,rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx
  choose p hp using fun u : kˣ => generalized f u (v u) (hv u) L
  refine ⟨v.support,p,fun n => ?_⟩
  rw [Finsupp.sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun u _ => hp u n

/-- Matrix entries are observations on the orbit of a standard basis vector. -/
theorem matrix [IsAlgClosed k] [CharZero k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι k) (hM : IsUnit M) (i j : ι) :
    ∃ (s : Finset kˣ) (p : kˣ → Polynomial k),
      ∀ n : ℕ, (M ^ n) i j = ∑ u ∈ s, (u : k) ^ n * (p u).eval (n : k) := by
  have hi : Function.Injective (Matrix.toLinAlgEquiv' M) := by
    obtain ⟨g,hg⟩ := (hM.map Matrix.toLinAlgEquiv').exists_left_inv
    exact Function.LeftInverse.injective (g := g) fun x => by
      rw [← Module.End.mul_apply,hg,Module.End.one_apply]
  obtain ⟨s,p,hp⟩ := expansion (Matrix.toLinAlgEquiv' M) hi (Pi.single j 1) (LinearMap.proj i)
  refine ⟨s,p,fun n => ?_⟩
  rw [← hp,← map_pow,LinearMap.proj_apply,Matrix.toLinAlgEquiv'_apply,Matrix.mulVec_single_one]
  rfl

end PeriodFactor.ExpOrbit
