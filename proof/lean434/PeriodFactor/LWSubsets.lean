import Mathlib.RingTheory.Localization.Integral
import PeriodFactor.GaloisSeparation
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart

/-!
# An odd constant term from a product over conjugates

If 2 exp(z) = 1 with z algebraic, take S to be all its conjugates and
expand the vanishing product ∏ x ∈ S, (1 - 2 exp x). Its empty subset
contributes 1. Every other subset contributes an even coefficient, so
the coefficient at exponent zero remains nonzero even if other subsets
sum to zero. All these subsets are permuted by the automorphisms of ℂ.
-/

noncomputable section
namespace PeriodFactor.Numbers.LW
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

def roots (p : ℚ[X]) : Finset ℂ := (p.aroots ℂ).toFinset
def arg (s : Finset ℂ) := ∑ z ∈ s, z
def coeff (s : Finset ℂ) := (-2 : ℤ) ^ s.card
def nz (p : ℚ[X]) : Finset (Finset ℂ) := (roots p).powerset.filter fun s => arg s ≠ 0

theorem odd_constant (p : ℚ[X]) :
    (∑ s ∈ (roots p).powerset with arg s = 0, coeff s) ≠ 0 := by
  let T := (roots p).powerset.filter fun s => arg s = 0
  have h : ∅ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),by simp [arg]⟩
  have hd : (2:ℤ) ∣ ∑ s ∈ T.erase ∅, coeff s := by
    apply Finset.dvd_sum
    intro s hs
    have hp : s.card ≠ 0 := by
      simpa only [Ne,card_eq_zero] using Finset.ne_of_mem_erase hs
    exact dvd_pow (by norm_num : (2:ℤ) ∣ -2) hp
  change (∑ s ∈ T, coeff s) ≠ 0
  rw [← Finset.add_sum_erase T coeff h, show coeff ∅ = 1 by simp [coeff]]
  omega

theorem equation {z : ℂ} (p : ℚ[X]) (hz : z ∈ roots p) (h : 2 * Complex.exp z = 1) :
    ∃ w : ℤ, w ≠ 0 ∧ (w:ℂ) + ∑ s ∈ nz p, (coeff s:ℂ) * Complex.exp (arg s) = 0 := by
  have H : (∏ u ∈ roots p, (1 + (-2:ℂ) * Complex.exp u)) = 0 :=
    Finset.prod_eq_zero hz (by rw [neg_mul,h,add_neg_cancel])
  rw [Finset.prod_one_add] at H
  have ident (s : Finset ℂ) :
      (∏ u ∈ s, (-2:ℂ) * Complex.exp u) = (coeff s:ℂ) * Complex.exp (arg s) := by
    rw [prod_mul_distrib,prod_const,arg,Complex.exp_sum]
    simp [coeff]
  simp_rw [ident] at H
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun s => arg s = 0)] at H
  refine ⟨_,odd_constant p,?_⟩
  rw [Int.cast_sum]
  have he : (∑ s ∈ (roots p).powerset with arg s = 0, (coeff s:ℂ)) =
      ∑ s ∈ (roots p).powerset with arg s = 0, (coeff s:ℂ) * Complex.exp (arg s) := by
    apply sum_congr rfl
    intro s hs
    rw [(mem_filter.mp hs).2,Complex.exp_zero,mul_one]
  rw [he]
  exact H


def twist (σ : ℂ ≃ₐ[ℚ] ℂ) (s : Finset ℂ) : Finset ℂ :=
  s.map σ.toEquiv.toEmbedding

theorem twist_arg (σ : ℂ ≃ₐ[ℚ] ℂ) (s : Finset ℂ) : arg (twist σ s) = σ (arg s) := by
  simp [twist,arg]

theorem twist_inv (σ : ℂ ≃ₐ[ℚ] ℂ) (s : Finset ℂ) : twist σ.symm (twist σ s) = s := by
  ext z
  simp [twist]

theorem twist_mem (p : ℚ[X]) (σ : ℂ ≃ₐ[ℚ] ℂ) (s : Finset ℂ) (hs : s ∈ nz p) :
    twist σ s ∈ nz p := by
  rw [nz,mem_filter,mem_powerset] at hs ⊢
  refine ⟨?_,by rw [twist_arg]; exact (map_ne_zero_iff σ σ.injective).mpr hs.2⟩
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
  have hm := hs.1 hu
  rw [roots,Multiset.mem_toFinset,mem_aroots] at hm ⊢
  exact ⟨hm.1,by change aeval (σ u) p = 0; rw [aeval_algHom_apply,hm.2,map_zero]⟩

theorem fixed_sum (p : ℚ[X]) (g : ℤ[X]) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    σ (∑ s ∈ nz p, (coeff s:ℂ) * aeval (arg s) g) =
      ∑ s ∈ nz p, (coeff s:ℂ) * aeval (arg s) g := by
  rw [map_sum]
  apply Finset.sum_nbij' (twist σ) (twist σ.symm) (twist_mem p σ) (twist_mem p σ.symm)
    (fun s _ => twist_inv σ s) (fun s _ => twist_inv σ.symm s)
  intro s _
  have hd : coeff (twist σ s) = coeff s := by simp [twist,coeff]
  rw [map_mul,map_intCast,twist_arg,hd]
  exact congrArg ((coeff s:ℂ) * ·) (aeval_algHom_apply (σ.restrictScalars ℤ) (arg s) g).symm


theorem arg_alg (p : ℚ[X]) (s : Finset ℂ) (hs : s ∈ nz p) :
    IsAlgebraic ℤ (arg s) := by
  have h0 : IsIntegral ℚ (arg s) := by
    apply IsIntegral.sum
    intro z hz
    have hm := mem_powerset.mp (mem_filter.mp hs).1 hz
    rw [roots, Multiset.mem_toFinset, mem_aroots] at hm
    exact (show IsAlgebraic ℚ z from ⟨p,hm.1,hm.2⟩).isIntegral
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr h0.isAlgebraic

theorem arg_polynomial (p : ℚ[X]) :
    ∃ P : ℤ[X], P.eval 0 ≠ 0 ∧ ∀ s ∈ nz p, arg s ∈ P.aroots ℂ := by
  have h : ∀ s ∈ nz p, ∃ q : ℤ[X], q.eval 0 ≠ 0 ∧ aeval (arg s) q = 0 := by
    intro s hs
    obtain ⟨q,hq,he⟩ := (arg_alg p s hs).exists_nonzero_coeff_and_aeval_eq_zero
      (mem_nonZeroDivisors_of_ne_zero (mem_filter.mp hs).2)
    exact ⟨q,by rwa [← coeff_zero_eq_eval_zero],he⟩
  choose! q hq he using h
  let P := ∏ s ∈ nz p, q s
  have h0 : P.eval 0 ≠ 0 := by
    rw [show P = _ from rfl,eval_prod]
    exact prod_ne_zero_iff.mpr hq
  refine ⟨P,h0,fun s hs => mem_aroots.mpr ⟨fun eq => h0 (by rw [eq,eval_zero]),?_⟩⟩
  rw [show P = _ from rfl,map_prod]
  exact prod_eq_zero hs (he s hs)

theorem arg_denominator (p : ℚ[X]) :
    ∃ k : ℤ, k ≠ 0 ∧ ∀ s ∈ nz p, IsIntegral ℤ ((k:ℂ) * arg s) := by
  choose! d hd hi using fun s hs => (arg_alg p s hs).exists_integral_multiple
  refine ⟨∏ s ∈ nz p, d s, prod_ne_zero_iff.mpr hd,fun s hs => ?_⟩
  rw [← zsmul_eq_mul,← prod_erase_mul _ _ hs, mul_zsmul]
  exact (hi s hs).smul _

end PeriodFactor.Numbers.LW
