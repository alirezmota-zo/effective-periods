import SegmentODE
import OptionalShuffle
import ExactEndpoints
import RawGenerators

/-! # The coefficient bound for a straight tangential path

The local ODE is needed only for convergent words. Shuffle with endpoint
singletons recovers the rest without increasing the length bound.
-/
noncomputable section
namespace NumericalBridge.Segment
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence
open Curves Curves.Series
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000
variable {ι : Type} {A : Words ℂ ι} {F : ℝ → List ι → ℂ}

/-- The alphabet need not contain the two endpoints, and repetitions of
endpoint letters in interior positions are permitted. -/
theorem straight_mem (q : ι ↪ ℂ) (alg : ∀ i, IsAlgebraic ℚ (q i))
    (clear : ∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, (t:ℂ) ≠ q i)
    (hs : IsShuffle A) (hz : ∀ i, q i = 0 ∨ q i = 1 → A [i] = 0)
    (H : SegmentODE q F A) (w : List ι) :
    A w ∈ lowerWeights {(tau:ℂ)} (raw true) w.length := by
  refine SegmentShuffle.optional_coeff_mem q hs hz ?_ w le_rfl
  intro v hv h1 h0
  obtain ⟨d,u,rfl⟩ : ∃ d : ℕ, ∃ u : Fin d → ι, v = (List.ofFn u).reverse :=
    ⟨_,v.reverse.get,by rw [List.ofFn_get,List.reverse_reverse]⟩
  cases d with
  | zero =>
    rw [List.ofFn_zero,List.reverse_nil]
    change aug A ∈ _
    rw [hs.aug]
    exact one_mem _
  | succ n =>
    have h0' : q (u 0) ≠ 0 := h0 _ (by rw [List.getLast?_reverse,List.ofFn_succ]; rfl)
    have h1' : q (u (Fin.last n)) ≠ 1 := h1 _ (by rw [SegmentODE.rev_succ]; rfl)
    rw [List.length_reverse,List.length_ofFn] at hv
    have hseg : A (List.ofFn u).reverse ∈ segmentsAt (n+1) :=
      (segmentsAt_admissible _).mpr ⟨q ∘ u,⟨fun i => alg (u i),fun i => clear (u i)⟩,
        ⟨h0',h1'⟩,H.value u (fun i => clear (u i)) h0' h1'⟩
    have hr : A (List.ofFn u).reverse ∈ raw true n := Or.inr (Or.inr ⟨rfl,hseg⟩)
    exact Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.mpr
      ⟨n,Set.mem_iUnion.mpr ⟨hv,hr⟩⟩))

/-- Affine reparametrization preserves the bound. At the two endpoints the
singleton conditions are imposed in the original coordinate system. -/
theorem scaled_mem (p : ι ↪ ℂ) (alg : ∀ i, IsAlgebraic ℚ (p i))
    {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hab : a ≠ b)
    (clear : ∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, a + (t:ℂ) * (b-a) ≠ p i)
    (hs : IsShuffle A) (hz : ∀ i, p i = a ∨ p i = b → A [i] = 0)
    (H : SegmentODE (fun i => (p i - a) / (b - a)) F A) (w : List ι) :
    A w ∈ lowerWeights {(tau:ℂ)} (raw true) w.length := by
  have hba := sub_ne_zero.mpr hab.symm
  let q : ι ↪ ℂ := ⟨fun i => (p i - a) / (b - a),by
    intro i j h
    exact p.injective (sub_left_inj.mp ((div_left_inj' hba).mp h))⟩
  apply straight_mem q _ _ hs _ H w
  · intro i
    change IsAlgebraic ℚ ((p i - a) / (b - a))
    rw [div_eq_mul_inv]
    exact ((alg i).sub ha).mul (hb.sub ha).inv
  · intro i t ht h
    apply clear i t ht
    rw [(eq_div_iff hba).mp h,add_sub_cancel]
  · intro i h
    apply hz i
    rcases h with h|h
    · left
      exact sub_eq_zero.mp (by simpa only [zero_mul] using (div_eq_iff hba).mp h)
    · right
      exact sub_left_inj.mp (by simpa only [one_mul] using (div_eq_iff hba).mp h)

end NumericalBridge.Segment
#print axioms NumericalBridge.Segment.straight_mem
#print axioms NumericalBridge.Segment.scaled_mem
