import RawCoordinates
import LowerKilled

/-! # Intrinsic detection and detection in a single choice of representatives -/
noncomputable section
namespace PeriodFactor.Numbers.Selection
open Moving Polynomial
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 130000

theorem detect_iff {big : Bool} (D : Selection {(tau:ℂ)} (raw big))
    {I : Type} (G : Grading k P) (T : I → P →ₐ[k] Polynomial P)
    (hG : G.H tau = monomial 1 tau) (hT : ∀ i, T i tau = monomial 1 tau)
    (ho : ∀ i a, (T i a).eval 1 = a)
    (hdeg : ∀ n (a : P), (a:ℂ) ∈ raw big n → (G.H a).natDegree ≤ n+1) (s : ℕ) :
    (∀ a : P, (a:ℂ) ∈ Submodule.span k (raw big s) →
      (a:ℂ) ∉ lowerWeights {(tau:ℂ)} (raw big) s →
      ∃ i, G.part (s+1) (Grading.tangent (T i)) a ≠ 0) ↔
    (∀ c : Fiber (fun j : D.Ix => j.1) s →₀ k, c ≠ 0 →
      ∃ i, G.part (s+1) (Grading.tangent (T i))
        (∑ j ∈ c.support, c j • D.picks (raw_le big) j.val) ≠ 0) := by
  let v (c : Fiber (fun j : D.Ix => j.1) s →₀ k) :=
    ∑ j ∈ c.support, c j • D.picks (raw_le big) j.val
  have coe (c) : (v c : ℂ) =
      ∑ j ∈ c.support, c j • (D.picks (raw_le big) j.val : ℂ) := by
    change P.val (∑ j ∈ c.support, c j • D.picks (raw_le big) j.val) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => map_smul P.val _ _)
  constructor
  · intro h c hc
    obtain ⟨ha,hb⟩ := D.separation (raw_le big) s c hc
    exact h (v c) (by rw [coe]; exact ha) (by rw [coe]; exact hb)
  · intro h a ha hb
    obtain ⟨c,hc,_⟩ := D.coordinates (raw_le big) s ha
    have hn : c ≠ 0 := by
      intro e
      subst c
      exact hb (by simpa using hc)
    obtain ⟨i,hi⟩ := h c hn
    have hk := lower_killed G (T i) hG (hT i) (ho i) hdeg s (a-v c) (by
      change P.val (a-v c) ∈ _
      rw [map_sub]
      change (a:ℂ) - (v c:ℂ) ∈ _
      rw [coe]
      exact hc)
    rw [map_sub,sub_eq_zero] at hk
    exact ⟨i,hk.trans_ne hi⟩

end PeriodFactor.Numbers.Selection

#check PeriodFactor.Numbers.Selection.detect_iff
#print axioms PeriodFactor.Numbers.Selection.detect_iff

