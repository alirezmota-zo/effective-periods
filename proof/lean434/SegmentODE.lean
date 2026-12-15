import PathStatements
import SegmentRec

/-! # Iterated integration from the triangular differential equation

Chronological letters are indexed by `Fin`, while the differential equation
removes the head of a list. Thus the list indexing a coefficient must be
reversed. Only one-sided limits are used at the endpoints, including for
words with interior occurrences of endpoint letters. -/
noncomputable section
namespace PeriodFactor.Numbers
open Set Filter Topology MeasureTheory

variable {α : Type}

namespace SegmentODE
set_option maxHeartbeats 850000
variable {p : α → ℂ} {F : ℝ → List α → ℂ} {S : List α → ℂ} {d : ℕ}

theorem rev_succ (w : Fin (d+1) → α) :
    (List.ofFn w).reverse = w (Fin.last d) :: (List.ofFn (w ∘ Fin.castSucc)).reverse := by
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append,
    List.reverse_singleton, List.singleton_append]
  rfl

theorem starts (w : Fin (d+1) → α) (h₀ : p (w 0) ≠ 0) :
    StartsRegular p (List.ofFn w).reverse :=
  ⟨w 0, by rw [List.getLast?_reverse, List.ofFn_succ]; rfl, h₀⟩

theorem cont (H : SegmentODE p F S) (w : Fin (d+1) → α) (h₀ : p (w 0) ≠ 0)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ContinuousAt (fun s => F s (List.ofFn w).reverse) t := by
  have h := starts w h₀
  rw [rev_succ] at h ⊢
  exact (H.deriv _ _ h t ht).continuousAt

/-- The value of every finite left limit of a solution is forced by the
differential equation. In particular the proof does not require an
integrable derivative at either endpoint in the classical sense. -/
theorem terminal
    (H : SegmentODE p F S) (w : Fin (d+1) → α) (h₀ : p (w 0) ≠ 0)
    {b : ℝ} (hb : b ∈ Ioc 0 1)
    (hi : IntegrableOn (segmentKernel 0 1 (p ∘ w)) (simplex (d+1) 0 b))
    {c : ℂ} (hc : Tendsto (fun t => F t (List.ofFn w).reverse) (𝓝[<] b) (𝓝 c)) :
    c = segmentRec (p ∘ w) b := by
  induction d using Nat.strong_induction_on generalizing b c with
  | h d ih =>
    have hs := starts w h₀
    rw [rev_succ] at hs hc
    have hint := segmentRec_integrable hb.1.le hi
    have hd : ∀ t ∈ Ioo 0 b, HasDerivAt (fun s => F s
        (w (Fin.last d) :: (List.ofFn (w ∘ Fin.castSucc)).reverse))
        (((t:ℂ) - (p ∘ w) (Fin.last d))⁻¹ * segmentRec ((p ∘ w) ∘ Fin.castSucc) t) t := by
      intro t ht
      have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1, ht.2.trans_le hb.2⟩
      have de := H.deriv _ _ hs t ht'
      rw [div_eq_inv_mul] at de
      have he : F t (List.ofFn (w ∘ Fin.castSucc)).reverse =
          segmentRec ((p ∘ w) ∘ Fin.castSucc) t := by
        cases d with
        | zero => simpa using H.nil t ht'
        | succ n =>
          have h₀' : p ((w ∘ Fin.castSucc) 0) ≠ 0 := by simpa using h₀
          exact ih n (Nat.lt_succ_self n) (w ∘ Fin.castSucc) h₀'
            ⟨ht'.1, ht'.2.le⟩ (prefix_integrable (w := p ∘ w) ht hi)
            (H.cont (w ∘ Fin.castSucc) h₀' ht').continuousWithinAt
      rw [← he]
      exact de
    rw [segmentRec_succ, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      hb.1 hd hint (H.zero _ _ hs) hc, sub_zero]


theorem value (H : SegmentODE p F S) (w : Fin (d+1) → α)
    (clear : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, (t:ℂ) ≠ p (w i))
    (h₀ : p (w 0) ≠ 0) (h₁ : p (w (Fin.last d)) ≠ 1) :
    S (List.ofFn w).reverse = segmentValue 0 1 (p ∘ w) := by
  have hi := segment_endpoint_integrable (w := p ∘ w) zero_ne_one
    (by simpa [Function.comp] using clear) h₀.symm h₁.symm
  rw [segmentValue_eq_segmentRec hi]
  apply H.terminal w h₀ ⟨zero_lt_one, le_rfl⟩ hi
  have hs := starts w h₀
  rw [rev_succ] at hs ⊢
  exact H.one _ _ hs h₁

end SegmentODE
end PeriodFactor.Numbers
#print axioms PeriodFactor.Numbers.SegmentODE.terminal
#print axioms PeriodFactor.Numbers.SegmentODE.value
