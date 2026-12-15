module

public import PeriodFactor.SignLift
public import PeriodFactor.SignRemainder
public import PeriodFactor.SturmJump
public import PeriodFactor.KZReverse

@[expose] public section


/-!
# Elimination of real algebraic coefficients

Two endpoint scores compute the sign of a polynomial at an isolated
simple root. Pointwise remainder handles degree drops. This proves
the equality of the two period presentations.
-/
noncomputable section
namespace PeriodFactor.Numbers.Sturm
open Polynomial KZ
variable {n : ℕ}

theorem eval_in (g : Polynomial ↥(D n)) (a : ℚ) :
    (fun x => (g.map (atPt x)).eval (a : ℝ)) ∈ D n := by
  let z : ↥(D n) := ⟨_, rat n a⟩
  have eq : (fun x => (g.map (atPt x)).eval (a : ℝ)) =
      (g.eval z).val := by
    funext x
    exact eval_map_apply (atPt x) z
  rw [eq]
  exact (g.eval z).property

theorem score_in (m : ℕ) (u v : Polynomial ↥(D n)) (a : ℚ) :
    (fun x => score m (u.map (atPt x)) (v.map (atPt x)) (a : ℝ)) ∈ D n := by
  induction m generalizing u v with
  | zero => exact (D n).zero_mem
  | succ m ih =>
    obtain ⟨w,hw⟩ := remainder u v
    simp only [score, ← hw]
    exact (D n).sub_mem (sgn ((D n).mul_mem (eval_in u a) (eval_in v a))) (ih v w)

theorem algebraic_sign (n : ℕ) (p : MvPolynomial (Fin n) realAlg) :
    Semi n {x | 0 < (MvPolynomial.aeval x p : ℝ)} := by
  obtain ⟨r,g,hr,hg⟩ := lift_polynomial p
  obtain ⟨a,b,p₀,f,ha,hb,hp,hf⟩ := isolate r hr
  obtain ⟨u,hu⟩ := lift_rational n p₀
  let J := fun (v : Polynomial ↥(D n)) (x : Fin n → ℝ) =>
    score (v.natDegree + 4) (u.map (atPt x)) (v.map (atPt x)) (b : ℝ) -
      score (v.natDegree + 4) (u.map (atPt x)) (v.map (atPt x)) (a : ℝ)
  have hJ (v : Polynomial ↥(D n)) : J v ∈ D n :=
    (D n).sub_mem (score_in _ u v b) (score_in _ u v a)
  have e (v : Polynomial ↥(D n)) (x : Fin n → ℝ) :
      J v x = 2 * Real.sign (f.eval r * (v.map (atPt x)).eval r) := by
    unfold J
    rw [hu,hp]
    exact jump ha hb hf (Nat.add_le_add_right natDegree_map_le 4)
  refine Eq.mpr (congrArg (Semi n) ?_) (pos ((D n).mul_mem (hJ 1) (hJ g)))
  ext x
  simp only [Set.mem_setOf_eq,Pi.mul_apply,e,Polynomial.map_one,eval_one,mul_one,hg,
    sign_mul]
  have hf' := hf r ⟨ha.le,hb.le⟩
  rcases lt_trichotomy (MvPolynomial.aeval x p : ℝ) 0 with hn|hz|hp'
  · rw [Real.sign_of_neg hn]
    rcases hf'.lt_or_gt with h|h <;>
      simp [Real.sign_of_neg,Real.sign_of_pos,h,hn.not_gt]
  · simp [hz]
  · rw [Real.sign_of_pos hp']
    rcases hf'.lt_or_gt with h|h <;>
      simp [Real.sign_of_neg,Real.sign_of_pos,h,hp']

end PeriodFactor.Numbers.Sturm

namespace PeriodFactor.Numbers

/-- The real-algebraic KZ presentations generate exactly the effective
numerical ring defined using rational integrands and rational domains. -/
theorem kz_eq : KZ.periodRing = P := KZ.periodRing_eq_P Sturm.algebraic_sign

end PeriodFactor.Numbers

