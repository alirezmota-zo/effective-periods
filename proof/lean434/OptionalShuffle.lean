import SegmentShuffle

/-! # Shuffle regularization for alphabets missing one or both endpoints

The constraints are imposed only at letters lying over 0 or 1. When an
endpoint is absent, that side requires no regularization.
-/
noncomputable section
namespace NumericalBridge.SegmentShuffle
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence
open Curves Curves.Series

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
variable {α : Type} {s : ℕ} {A : Words ℂ α} {S : Subalgebra k ℂ}

private theorem one_sided (f : List α → ℂ) (i : α)
    (hz : ∀ u, shuffleSum f u [i] = 0)
    (good : ∀ w : List α, w.length ≤ s → w.head? ≠ some i → f w ∈ S)
    (w : List α) (hw : w.length ≤ s) : f w ∈ S := by
  refine reduce_head S.toSubmodule i (fun u => u.length ≤ s) 0 f ?_ good ?_ w hw
  · intro u hu v hv
    simpa only [length_of_mem_shuffles hv,List.length_cons,List.length_nil] using hu
  · intro u
    simp [hz]

private theorem off_endpoint (q : α ↪ ℂ) {i : α} {z : ℂ} (hi : q i = z)
    {x : Option α} (hx : x ≠ some i) : ∀ j, x = some j → q j ≠ z := by
  intro j hj he
  exact hx (hj.trans (congrArg some (q.injective (he.trans hi.symm))))

theorem optional_coeff_mem (q : α ↪ ℂ)
    (hs : IsShuffle A) (hz : ∀ i, q i = 0 ∨ q i = 1 → A [i] = 0)
    (good : ∀ w : List α, w.length ≤ s →
      (∀ i, w.head? = some i → q i ≠ 1) →
      (∀ i, w.getLast? = some i → q i ≠ 0) → A w ∈ S)
    (w : List α) (hw : w.length ≤ s) : A w ∈ S := by
  by_cases h0 : ∃ a, q a = 0
  · obtain ⟨a,ha⟩ := h0
    have za := hz a (.inl ha)
    by_cases h1 : ∃ b, q b = 1
    · obtain ⟨b,hb⟩ := h1
      have hab : a ≠ b := fun e => zero_ne_one (ha.symm.trans ((congrArg q e).trans hb))
      exact coeff_mem hs hab za (hz b (.inr hb)) (s := s)
        (fun v hv h₁ h₂ => good v hv (off_endpoint q hb h₁) (off_endpoint q ha h₂)) w hw
    · have hr : A w.reverse.reverse ∈ S := by
        refine one_sided (fun v => A v.reverse) a (s := s) ?_ ?_ w.reverse
          (by rwa [List.length_reverse])
        · intro u
          rw [reverse_shuffle,hs.shuffle,za,mul_zero]
        · intro v hv h
          refine good v.reverse (by rwa [List.length_reverse]) (fun i _ e => h1 ⟨i,e⟩) ?_
          rw [List.getLast?_reverse]
          exact off_endpoint q ha h
      rwa [List.reverse_reverse] at hr
  · by_cases h1 : ∃ b, q b = 1
    · obtain ⟨b,hb⟩ := h1
      refine one_sided A b (s := s) ?_ ?_ w hw
      · intro u
        rw [hs.shuffle,hz b (.inr hb),mul_zero]
      · exact fun v hv h => good v hv (off_endpoint q hb h) (fun i _ e => h0 ⟨i,e⟩)
    · exact good w hw (fun i _ e => h1 ⟨i,e⟩) (fun i _ e => h0 ⟨i,e⟩)

#print axioms optional_coeff_mem
end NumericalBridge.SegmentShuffle
