import SegmentODEBinary

/-! # The forward differential equation determines the binary shuffle path

No duality or regularity of endpoint-divergent derivatives is required.
The triangular ODE fixes every admissible coefficient. The two shuffle
algebra slices then fix the whole series.
-/
noncomputable section
namespace NumericalBridge.Depth.Ordinary
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence
open Curves MixedTate EDS

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 270000

variable {A : Words ℂ Bool} {F : ℝ → List Bool → ℂ}

private theorem binary_admissible (ha : IsShuffle A)
    (H : SegmentODE pole F A) {w : List Bool} (hw : EDS.Admissible w) :
    A w = numerical w := by
  obtain ⟨d,u,rfl⟩ : ∃ d : ℕ, ∃ u : Fin d → Bool, w = (List.ofFn u).reverse :=
    ⟨_,w.reverse.get,by rw [List.ofFn_get,List.reverse_reverse]⟩
  cases d with
  | zero => rw [List.ofFn_zero,List.reverse_nil,ha.nil,numerical_shuffle.nil]
  | succ n =>
    have h₀ : u 0 = true := by
      have h := hw.1
      rw [EndY,List.getLast?_reverse,List.ofFn_succ,List.head?_cons] at h
      cases e : u 0 <;> simp_all
    have h₁ : u (Fin.last n) = false := by
      have h := hw.2
      rw [SegmentODE.rev_succ,List.head?_cons] at h
      cases e : u (Fin.last n) <;> simp_all
    rw [numerical_segment u h₀ h₁]
    apply H.value u
    · intro i t ht
      cases u i
      · simpa [pole] using ht.1.ne'
      · simpa [pole] using ht.2.ne
    · simp [h₀,pole]
    · simp [h₁,pole]

theorem numerical_of_ode (ha : IsShuffle A) (hz : ∀ i, A [i] = 0)
    (H : SegmentODE pole F A) : A = numerical := by
  let e := evalShuffle ha
  have ew (w) : e (word ℚ w) = A w := evalShuffle_word _ _
  have he : e = regular := by
    apply (xSlice ℚ).ext
    · rw [ew,hz,regular_x]
    have he' : e.comp (H1 ℚ).val = regular.comp (H1 ℚ).val := by
      apply (ySlice ℚ).ext
      · change e (word ℚ [true]) = regular (word ℚ [true])
        rw [ew,hz,regular_y]
      intro c
      change e c.val = regular c.val
      refine supported_le (LinearMap.eqLocus e.toLinearMap regular.toLinearMap)
        ?_ (show c.val ∈ supported ℚ EDS.Admissible from c.property)
      intro w hw
      change e (word ℚ w) = regular (word ℚ w)
      rw [ew,binary_admissible ha H hw,numerical_apply]
    exact fun c => DFunLike.congr_fun he' c
  refine Series.ext fun w _ => ?_
  rw [← ew,he,numerical_apply]
end NumericalBridge.Depth.Ordinary
#print axioms NumericalBridge.Depth.Ordinary.numerical_of_ode
