import RawGenerators
import PeriodFactor.GradedTest

/-!
# Matching degree forces a scalar

At the origin of an effective grading, all positive-weight generators
vanish. On either of the two generated algebras, every degree-zero element
is therefore a scalar. Only stability in that algebra is needed for the
matching part of a tangent.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Polynomial Moving
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000

variable (G : Grading k P) (big : Bool) (ht : G.H tau = monomial 1 tau)
    (h : ∀ n (a : P), (a:ℂ) ∈ raw big n → G.H a = monomial (n+1) a)
include ht h

theorem grade_eval_zero (b : P) (hb : (b:ℂ) ∈ baseAlg big) :
    ∃ u : k, (G.H b).eval 0 = algebraMap k P u := by
  have aux (x : ℂ) (hx : x ∈ baseAlg big) :
      ∃ v : P, (v:ℂ) = x ∧ ∃ u : k, (G.H v).eval 0 = algebraMap k P u := by
    rw [← raw_eq big] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with htau|hs
      · refine ⟨tau,(Set.mem_singleton_iff.mp htau).symm,0,?_⟩
        rw [ht,eval_monomial,pow_one,mul_zero,map_zero]
      · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hs
        let v : P := ⟨x,raw_le big n hn⟩
        refine ⟨v,rfl,0,?_⟩
        rw [h n v hn,eval_monomial,zero_pow (Nat.succ_ne_zero n),mul_zero,map_zero]
    | algebraMap r =>
      refine ⟨algebraMap k P r,rfl,r,?_⟩
      rw [G.H.commutes,Polynomial.algebraMap_apply,eval_C]
    | add x y _ _ hx hy =>
      obtain ⟨a,rfl,u,hu⟩ := hx
      obtain ⟨b,rfl,v,hv⟩ := hy
      refine ⟨a+b,rfl,u+v,?_⟩
      rw [map_add,eval_add,hu,hv,map_add]
    | mul x y _ _ hx hy =>
      obtain ⟨a,rfl,u,hu⟩ := hx
      obtain ⟨b,rfl,v,hv⟩ := hy
      refine ⟨a*b,rfl,u*v,?_⟩
      rw [map_mul,eval_mul,hu,hv,map_mul]
  obtain ⟨v,e,hv⟩ := aux b hb
  rw [show b = v from Subtype.ext e.symm]
  exact hv

theorem grade_scalar (s : ℕ) (a : P) (ha : (a:ℂ) ∈ raw big s)
    (T : P →ₐ[k] Polynomial P)
    (hb : ((G.part (s+1) (Grading.tangent T) a : P):ℂ) ∈ baseAlg big) :
    ∃ u : k, G.part (s+1) (Grading.tangent T) a = algebraMap k P u := by
  obtain ⟨u,hu⟩ := grade_eval_zero G big ht h _ hb
  refine ⟨u,?_⟩
  rw [G.part_at _ _ (h s a ha),if_pos le_rfl,Nat.sub_self] at hu ⊢
  rwa [G.graded,eval_monomial,pow_zero,mul_one] at hu

end PeriodFactor.Numbers

#check PeriodFactor.Numbers.grade_scalar
#print axioms PeriodFactor.Numbers.grade_scalar
