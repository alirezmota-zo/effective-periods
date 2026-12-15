import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Nat.Find

/-!
# A common decreasing rank for operators on a weighted spanning family

The family may have relations. Each vector gets the least strict weight
bound for a presentation in the family, independently of the operator.
-/

namespace PeriodFactor.Moving

theorem span_rank {k A J : Type*} [Field k] [AddCommGroup A] [Module k A]
    (X : J → A) (w : J → ℕ) (hX : Submodule.span k (Set.range X) = ⊤) :
    ∃ rank : A → ℕ, ∀ D : Module.End k A,
      (∀ j, D (X j) ∈ Submodule.span k (X '' {i | w i < w j})) →
      ∀ a, D a ≠ 0 → rank (D a) < rank a := by
  classical
  let W (n : ℕ) := Submodule.span k (X '' {i | w i < n})
  have mono : Monotone W := by
    intro m n h
    exact Submodule.span_mono (Set.image_mono (fun _ hi => lt_of_lt_of_le hi h))
  have cover (a : A) : ∃ n, a ∈ W n := by
    have ha : a ∈ Submodule.span k (Set.range X) := by rw [hX]; exact Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      exact ⟨w j + 1,Submodule.subset_span ⟨j,Nat.lt_succ_self _,rfl⟩⟩
    | zero => exact ⟨0,(W 0).zero_mem⟩
    | add a b _ _ ha hb =>
      obtain ⟨m,hm⟩ := ha
      obtain ⟨n,hn⟩ := hb
      exact ⟨max m n,(W _).add_mem (mono (le_max_left m n) hm) (mono (le_max_right m n) hn)⟩
    | smul c a _ ha =>
      obtain ⟨m,hm⟩ := ha
      exact ⟨m,(W _).smul_mem c hm⟩
  refine ⟨fun a => Nat.find (cover a),fun D hd a hn => ?_⟩
  have drop (n : ℕ) : W (n+1) ≤ (W n).comap D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact mono (Nat.le_of_lt_succ hj) (hd j)
  have ha := Nat.find_spec (cover a)
  change Nat.find (cover (D a)) < Nat.find (cover a)
  cases h : Nat.find (cover a) with
  | zero =>
    rw [h] at ha
    have hz : a = 0 := by simpa [W] using ha
    exact (hn (hz ▸ map_zero D)).elim
  | succ n =>
    rw [h] at ha
    exact Nat.lt_succ_of_le (Nat.find_min' (cover (D a)) (drop n ha))

end PeriodFactor.Moving
