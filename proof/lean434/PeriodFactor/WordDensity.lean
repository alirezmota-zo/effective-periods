import PeriodFactor.OrbitWords
import PeriodFactor.Ternary

/-!
# Linear propagation from words realizing right translations

Cross multiplication turns a homogeneous linear equation with complex
coefficients into a polynomial identity over the ground field. Evaluating
this identity at the first of two ground-field points gives their common
ratio. Density on the invertible locus returns the same ratio at the
original matrix.
-/

noncomputable section
namespace PeriodFactor
open MvPolynomial

namespace FiniteMotion

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype ι]

private theorem eval_right (B : Matrix ι ι K) (T : Matrix ι ι k)
    (p : MvPolynomial (ι × ι) k) :
    aeval (flat B) (aeval (fun ij : ι × ι => ∑ j, X (ij.1,j) * C (T j ij.2)) p) =
      aeval (flat (B * T.map (algebraMap k K))) p := by
  rw [comp_aeval_apply]
  have e : (fun ij : ι × ι => aeval (R := k) (flat B)
        (∑ j, X (ij.1,j) * C (T j ij.2))) = flat (B * T.map (algebraMap k K)) := by
    funext ⟨i,l⟩
    simp [flat,Matrix.mul_apply]
  rw [e]

variable [DecidableEq ι]

theorem right_ratio [IsAlgClosed k] {B : Matrix ι ι K} (hb : IsUnit B)
    (F G : MvPolynomial (ι × ι) k) (hf : aeval (flat B) F ≠ 0)
    (h : ∀ Q R : Matrix ι ι k, Point (flat B) (flat Q) → Point (flat B) (flat R) →
      IsUnit Q → IsUnit R →
      aeval (flat B) F * aeval (flat (B * (Q⁻¹ * R).map (algebraMap k K))) G =
      aeval (flat B) G * aeval (flat (B * (Q⁻¹ * R).map (algebraMap k K))) F) :
    ∃ c : k, aeval (flat B) G = algebraMap k K c * aeval (flat B) F := by
  let D := detPoly ι k
  have hd : aeval (flat B) D ≠ 0 := by
    rw [show D = detPoly ι k from rfl,eval_det]
    exact (B.isUnit_iff_isUnit_det.mp hb).ne_zero
  have unit (q : ι × ι → k) (hne : aeval q D ≠ 0) : IsUnit (restore q) := by
    rw [Matrix.isUnit_iff_isUnit_det,← eval_det (k := k),isUnit_iff_ne_zero]
    exact hne
  obtain ⟨q,hq,hn⟩ := exists_point (b := flat B) (D * F)
    (by rw [map_mul]; exact mul_ne_zero hd hf)
  rw [map_mul] at hn
  have hF := right_ne_zero_of_mul hn
  let c := aeval q G / aeval q F
  refine ⟨c,?_⟩
  suffices e : aeval (flat B) (G - C c * F) = 0 by
    rwa [map_sub,map_mul,aeval_C,sub_eq_zero] at e
  apply dense D hd
  intro r hr hnr
  let Q := restore q
  let R := restore r
  let T := Q⁻¹ * R
  have uQ := unit q (left_ne_zero_of_mul hn)
  have hu := h Q R hq hr uQ (unit r hnr)
  let φ : MvPolynomial (ι × ι) k →ₐ[k] MvPolynomial (ι × ι) k :=
    aeval fun ij => ∑ j, X (ij.1,j) * C (T j ij.2)
  have hz := hq (F * φ G - G * φ F) (by
    unfold φ
    rw [map_sub,map_mul,map_mul,eval_right,eval_right,sub_eq_zero]
    exact hu)
  have eq : Q * T = R := Q.mul_nonsing_inv_cancel_left R (Q.isUnit_iff_isUnit_det.mp uQ)
  have ev (p : MvPolynomial (ι × ι) k) : aeval q (φ p) = aeval r p := by
    have e : T.map (algebraMap k k) = T := by ext; simp
    exact (eval_right Q T p).trans (by rw [e,eq]; rfl)
  rw [map_sub,map_mul,map_mul,ev,ev,sub_eq_zero] at hz
  rw [map_sub,map_mul,aeval_C,Algebra.algebraMap_self_apply,sub_eq_zero]
  unfold c
  rw [div_mul_eq_mul_div,eq_div_iff hF,mul_comm]
  exact hz

end FiniteMotion

namespace Numbers.HodgeWords
open FiniteMotion
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
variable {I : Type} {H : I → HPath}

/-- A common matrix for any two observations. Only the two specified
values must be realized by a word. -/
def MatrixWords (H : I → HPath) : Prop :=
  ∀ a b : P, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (B : Matrix ι ι ℂ) (F G : MvPolynomial (ι × ι) k),
    IsUnit B ∧ aeval (flat B) F = (a : ℂ) ∧ aeval (flat B) G = (b : ℂ) ∧
    ∀ Q R : Matrix ι ι k, Point (flat B) (flat Q) → Point (flat B) (flat R) →
      IsUnit Q → IsUnit R → ∃ l : List (Letter I),
        (act H l a : ℂ) = aeval (flat (B * (Q⁻¹ * R).map (algebraMap k ℂ))) F ∧
        (act H l b : ℂ) = aeval (flat (B * (Q⁻¹ * R).map (algebraMap k ℂ))) G

theorem MatrixWords.linear (h : MatrixWords H) : LinearOrbit H := by
  intro a b x y he
  have h0 : x * (a : ℂ) + y * (b : ℂ) = 0 := he []
  by_cases ha : (a : ℂ) = 0
  · have hA : a = 0 := Subtype.ext ha
    rw [ha,mul_zero,zero_add,mul_eq_zero] at h0
    rcases h0 with hy | hb
    · simp [hA,hy]
    · simp [hA,show b = 0 from Subtype.ext hb]
  by_cases hy : y = 0
  · rw [hy,zero_mul,add_zero] at h0
    simp [hy,(mul_eq_zero.mp h0).resolve_right ha]
  obtain ⟨ι,_,_,B,F,G,hB,hF,hG,hp⟩ := h a b
  obtain ⟨c,hc⟩ := right_ratio hB F G (hF.symm ▸ ha) (by
    intro Q R hQ hR uQ uR
    obtain ⟨l,hl,hr⟩ := hp Q R hQ hR uQ uR
    rw [hF,hG,← hl,← hr]
    apply mul_left_cancel₀ hy
    linear_combination (a : ℂ) * he l - (act H l a : ℂ) * h0)
  rw [hF,hG] at hc
  have hb : b = algebraMap k P c * a := Subtype.ext hc
  have hx : x + y * algebraMap k ℂ c = 0 := by
    apply mul_right_cancel₀ ha
    rw [add_mul,mul_assoc,← hc,zero_mul,h0]
  rw [hb,map_mul,genericPoint.commutes,← mul_assoc,← add_mul,hx,zero_mul]

end Numbers.HodgeWords
end PeriodFactor

