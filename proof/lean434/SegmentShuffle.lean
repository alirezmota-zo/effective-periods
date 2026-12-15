import PeriodFactor.Numbers
import PathStatements

/-! # Endpoint regularization by singleton shuffles

For any alphabet, every coefficient of a shuffle character vanishing at two
specified letters belongs to the k-linear span of the admissible coefficients
of the *same length*. No product of lower coefficients is needed.

The prefix induction adapts the recursion in OpenAI's Curves/Integrals/PathOps.
The predicate on words keeps both the degree and the opposite endpoint
under control. Reversal gives the second induction.
-/
noncomputable section
namespace NumericalBridge.SegmentShuffle
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence
open Curves Curves.Series

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
variable {ι : Type} {i a b : ι} {s : ℕ}

private theorem keep_tail (hab : a ≠ b) (u : List ι)
    (hu : (b :: u).getLast? ≠ some a) (v : List ι) (hv : v ∈ shuffles u [b]) :
    v.getLast? ≠ some a := by
  induction u generalizing v with
  | nil =>
    simp only [shuffles_nil_left,List.mem_singleton] at hv
    exact hv.symm ▸ hu
  | cons c u ih =>
    simp only [shuffles_cons_cons,shuffles_nil_right,List.mem_append,List.mem_map,
      List.mem_singleton] at hv
    rcases hv with ⟨r,hr,rfl⟩|⟨r,rfl,rfl⟩
    · have h : (b :: u).getLast? ≠ some a := by
        cases u with
        | nil => simpa using hab.symm
        | cons d u => simpa only [List.getLast?_cons_cons] using hu
      have h' := ih h r hr
      cases r with
      | nil => have hbad := length_of_mem_shuffles hr; simp at hbad
      | cons d r => rw [List.getLast?_cons_cons]; exact h'
    · exact hu

private theorem end_insert (f : List ι → ℂ) (u : List ι) (i b : ι) :
    shuffleSum f (u ++ [b]) [i] =
      shuffleSum (fun w => f (w ++ [b])) u [i] + f (u ++ [b,i]) := by
  induction u generalizing f with
  | nil => simp [shuffleSum_cons_cons,add_comm]
  | cons c u ih =>
    simp only [List.cons_append,shuffleSum_cons_cons,shuffleSum_nil_right,ih]
    abel

theorem reverse_shuffle (f : List ι → ℂ) (u : List ι) (i : ι) :
    shuffleSum (fun w => f w.reverse) u [i] = shuffleSum f u.reverse [i] := by
  induction u generalizing f with
  | nil => simp
  | cons b u ih =>
    rw [List.reverse_cons, end_insert, shuffleSum_cons_cons, shuffleSum_nil_right]
    simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using
      congrArg (· + f (u.reverse ++ [b,i])) (ih (fun w => f (w ++ [b])))

theorem reduce_head (S : Submodule k ℂ) (i : ι)
    (P : List ι → Prop) (m : ℕ) (f : List ι → ℂ)
    (hp : ∀ u, P (i :: u) → ∀ v ∈ shuffles u [i], P v)
    (hz : ∀ u : List ι, P u → u.head? ≠ some i → f u ∈ S)
    (hs : ∀ u, shuffleSum f u [i] + m * f (i :: u) = 0)
    (w : List ι) (hw : P w) : f w ∈ S := by
  induction w generalizing P m f with
  | nil => exact hz _ hw (by simp)
  | cons a w ih =>
    by_cases ha : a = i
    · subst a
      refine ih (fun u => P (i :: u)) (m+1) (fun u => f (i :: u)) ?_ ?_ ?_ hw
      · intro u hu v hv
        apply hp (i :: u) hu
        rw [shuffles_cons_cons]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
      · intro u hu hne
        have e : shuffleSum f u [i] - f (i :: u) ∈ S := by
          cases u with
          | nil => simp
          | cons b v =>
            rw [shuffleSum_cons_cons, shuffleSum_nil_right,add_sub_cancel_right]
            apply S.list_sum_mem
            intro z hz'
            obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz'
            apply hz (b :: r) _ hne
            apply hp (b :: v) hu
            rw [shuffles_cons_cons]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
        have hc : (m : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        apply (S.smul_mem_iff hc).mp
        rw [Algebra.smul_def,map_add,map_one,map_natCast]
        have he : ((m:ℂ)+1) * f (i :: u) = -(shuffleSum f u [i] - f (i :: u)) := by
          linear_combination hs u
        rw [he]
        exact S.neg_mem e
      · intro u
        have h := hs (i :: u)
        rw [shuffleSum_cons_cons, shuffleSum_nil_right] at h
        rw [Nat.cast_add, Nat.cast_one, _root_.add_mul, one_mul]
        linear_combination h
    · exact hz _ hw (by simpa)


/-- An arbitrary condition on word length is preserved. For instance
one may take a single degree, or the degrees below a finite cutoff. -/
theorem linear_mem {f : List ι → ℂ} {S : Submodule k ℂ} (K : ℕ → Prop)
    (hs : IsShuffle f) (hab : a ≠ b) (ha : f [a] = 0) (hb : f [b] = 0)
    (good : ∀ w : List ι, K w.length → w.head? ≠ some b → w.getLast? ≠ some a → f w ∈ S)
    (w : List ι) (hw : K w.length) : f w ∈ S := by
  have left (v : List ι) (hv : K v.length) (he : v.getLast? ≠ some a) : f v ∈ S := by
    refine reduce_head S b (fun z => K z.length ∧ z.getLast? ≠ some a) 0 f ?_ ?_ ?_ v ⟨hv,he⟩
    · intro u hu z hz
      refine ⟨?_,keep_tail hab u hu.2 z hz⟩
      simpa only [length_of_mem_shuffles hz,List.length_cons,List.length_nil] using hu.1
    · exact fun z hz h => good z hz.1 h hz.2
    · intro u
      simp [hs.shuffle,hb]
  have rev (v : List ι) (hv : K v.length) : f v.reverse ∈ S := by
    refine reduce_head S a (fun z => K z.length) 0 (fun z => f z.reverse) ?_ ?_ ?_ v hv
    · intro u hu z hz
      simpa only [length_of_mem_shuffles hz,List.length_cons,List.length_nil] using hu
    · intro z hz h
      exact left z.reverse (by rwa [List.length_reverse]) (by rwa [List.getLast?_reverse])
    · intro u
      simp only [reverse_shuffle,hs.shuffle,ha,mul_zero,Nat.cast_zero,zero_mul,add_zero]
  simpa only [List.reverse_reverse] using rev w.reverse (by rwa [List.length_reverse])

variable {A : Words ℂ ι}

theorem coeff_mem {S : Subalgebra k ℂ}
    (hs : IsShuffle A) (hab : a ≠ b) (ha : A [a] = 0) (hb : A [b] = 0)
    (good : ∀ w : List ι, w.length ≤ s → w.head? ≠ some b → w.getLast? ≠ some a → A w ∈ S)
    (w : List ι) (hw : w.length ≤ s) : A w ∈ S :=
  linear_mem (S := S.toSubmodule) (· ≤ s) hs hab ha hb good w hw

theorem coeff_span (hs : IsShuffle A) (hab : a ≠ b) (ha : A [a] = 0) (hb : A [b] = 0)
    (w : List ι) :
    A w ∈ Submodule.span k {x : ℂ | ∃ v : List ι, v.length = w.length ∧
      v.head? ≠ some b ∧ v.getLast? ≠ some a ∧ A v = x} := by
  refine linear_mem (· = w.length) hs hab ha hb ?_ w rfl
  intro v h h₁ h₂
  apply Submodule.subset_span
  exact ⟨v,h,h₁,h₂,rfl⟩

#print axioms linear_mem
#print axioms coeff_mem
#print axioms coeff_span
end NumericalBridge.SegmentShuffle
