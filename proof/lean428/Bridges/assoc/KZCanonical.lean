import KZOrdinary
import KZBridge

/-! # Canonical numerical regularization, in every length
The regularization projection of the shuffle algebra evaluates each
coefficient by a homogeneous finite linear combination of absolutely
convergent words. Existence of a geometric path is not used.
-/
noncomputable section
namespace NumericalBridge.Depth.Ordinary
open OAI.NumberTheory.Transcendence
open Curves MixedTate EDS Hoffman
set_option maxHeartbeats 1300000

def value : H ℚ →ₗ[ℚ] ℂ := H.lift (V 1)

theorem value_mul (P Q : H ℚ) (hP : P ∈ supported ℚ EDS.Admissible)
    (hQ : Q ∈ supported ℚ EDS.Admissible) :
    value (P * Q) = value P * value Q := by
  refine supported_le (LinearMap.eqLocus (value.comp (LinearMap.mulRight ℚ Q))
    ((LinearMap.mulRight ℚ (value Q)).comp value)) ?_ hP
  intro u hu
  refine supported_le (LinearMap.eqLocus (value.comp (LinearMap.mulLeft ℚ (word ℚ u)))
    ((LinearMap.mulLeft ℚ (value (word ℚ u))).comp value)) ?_ hQ
  intro v hv
  change value (word ℚ u * word ℚ v) = value (word ℚ u) * value (word ℚ v)
  simp [H.word_mul, value, map_shuffleSum, endpoint hu hv]

def ordinary : H0 ℚ →ₐ[ℚ] ℂ :=
  AlgHom.ofLinearMap (value.comp (H0 ℚ).val.toLinearMap)
    (by change value (word ℚ []) = 1; simp [value])
    (fun P Q => value_mul P.val Q.val P.property Q.property)

def regular : H ℚ →ₐ[ℚ] ℂ := ordinary.comp (regAll ℚ)

theorem regular_eq {w : List Bool} (h : EDS.Admissible w) :
    regular (word ℚ w) = V 1 w := by
  let z : H0 ℚ := ⟨word ℚ w,word_mem h⟩
  change ordinary ((ySlice ℚ).proj ((xSlice ℚ).proj ((H1 ℚ).val (forget ℚ z)))) = _
  rw [(xSlice ℚ).proj_const,(ySlice ℚ).proj_const]
  exact H.lift_word (V 1) w

theorem regular_x : regular (word ℚ [false]) = 0 := by
  change ordinary ((ySlice ℚ).proj ((xSlice ℚ).proj (word ℚ [false]))) = 0
  rw [(xSlice ℚ).proj_x,map_zero,map_zero]

theorem regular_y : regular (word ℚ [true]) = 0 := by
  change ordinary ((ySlice ℚ).proj ((xSlice ℚ).proj ((H1 ℚ).val (y ℚ)))) = 0
  rw [(xSlice ℚ).proj_const,(ySlice ℚ).proj_x,map_zero]

def numerical : Words ℂ Bool := Series.of (fun w => regular (word ℚ w))

theorem numerical_apply (w) : numerical w = regular (word ℚ w) :=
  Series.of_apply _ (by trivial)

theorem numerical_shuffle : IsShuffle numerical where
  nil := by rw [numerical_apply,word_nil,map_one]
  shuffle u v := by
    rw [numerical_apply,numerical_apply,← map_mul,H.word_mul,map_shuffleSum]
    exact shuffleSum_congr (fun w _ => numerical_apply w)

theorem numerical_letter (a : Bool) : numerical [a] = 0 := by
  rw [numerical_apply]
  cases a
  · exact regular_x
  · exact regular_y

theorem numerical_realizes : Realizes numerical := by
  intro s hs
  change numerical (code s) = _
  rw [numerical_apply,regular_eq ⟨code_end s,hs.code_head⟩,V,hs.G_eq]
  push_cast
  rfl

def evalShuffle {A : Words ℂ Bool} (h : IsShuffle A) : H ℚ →ₐ[ℚ] ℂ :=
  AlgHom.ofLinearMap (H.lift A)
    (by rw [← word_nil,H.lift_word]; exact h.nil)
    (by
      intro P Q
      induction P using H.induction_word with
      | word u =>
        induction Q using H.induction_word with
        | word v => simp [H.word_mul,map_shuffleSum,h.shuffle]
        | _ => simp [mul_add, *]
      | _ => simp [add_mul, *])

theorem evalShuffle_word {A : Words ℂ Bool} (h : IsShuffle A) (w) :
    evalShuffle h (word ℚ w) = A w := H.lift_word _ _

theorem equals_numerical {A : Words ℂ Bool} (h : IsKZ A) : A = numerical := by
  let e := evalShuffle h.toIsShuffle
  have ew (w) : e (word ℚ w) = A w := evalShuffle_word _ _
  have he : e = regular := by
    apply (xSlice ℚ).ext
    · rw [ew,h.letter,regular_x]
    have he' : e.comp (H1 ℚ).val = regular.comp (H1 ℚ).val := by
      apply (ySlice ℚ).ext
      · change e (word ℚ [true]) = regular (word ℚ [true])
        rw [ew,h.letter,regular_y]
      intro c
      change e c.val = regular c.val
      refine supported_le (LinearMap.eqLocus e.toLinearMap regular.toLinearMap)
        ?_ (show c.val ∈ supported ℚ EDS.Admissible from c.property)
      intro w hw
      change e (word ℚ w) = regular (word ℚ w)
      rw [ew,regular_eq hw]
      exact h.aux_value hw.1 hw.2
    exact fun c => DFunLike.congr_fun he' c
  refine Series.ext fun w _ => ?_
  rw [← ew,he,numerical_apply]

end NumericalBridge.Depth.Ordinary
#print axioms NumericalBridge.Depth.Ordinary.numerical_realizes
#print axioms NumericalBridge.Depth.Ordinary.numerical_shuffle
#print axioms NumericalBridge.Depth.Ordinary.equals_numerical
