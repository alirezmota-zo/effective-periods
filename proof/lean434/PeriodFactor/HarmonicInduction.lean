import PeriodFactor.HarmonicGenerators

/-!
# Bounded induction for words of natural numbers

Dual lexicographic order alone admits infinite descending chains. At fixed
length and bounded sum, the set of words is finite. We can therefore select
a lexicographically minimal counterexample within a length induction.
-/

namespace PeriodFactor.Harmonic

private theorem finite_bounded_words (m n : ℕ) :
    {u : List ℕ | u.length = n ∧ u.sum ≤ m}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List ℕ)).subset
    intro u hu
    exact List.length_eq_zero_iff.mp hu.1
  | succ n ih =>
    apply (Set.Finite.image2 List.cons (Set.finite_Iic m) ih).subset
    rintro (_ | ⟨a,u⟩) ⟨hl,hs⟩
    · simp at hl
    · rw [List.length_cons] at hl
      rw [List.sum_cons] at hs
      exact ⟨a,show a ≤ m by omega,u,⟨Nat.succ.inj hl,by omega⟩,rfl⟩

/-- Induct on length, then on lexicographic order for the reversed alphabet,
requiring that the sum never increase. -/
theorem word_induction {P : List ℕ → Prop} (w : List ℕ)
    (step : ∀ x : List ℕ, (∀ t : List ℕ, t.sum ≤ x.sum →
      (t.length < x.length ∨ t.length = x.length ∧
        t.map OrderDual.toDual < x.map OrderDual.toDual) → P t) → P x) : P w := by
  induction w using (InvImage.wf (@List.length ℕ) wellFounded_lt).induction with
  | h w ih =>
    by_contra hn
    let bad := {u : List ℕ | u.length = w.length ∧ u.sum ≤ w.sum ∧ ¬ P u}
    have hb : bad.Finite := (finite_bounded_words w.sum w.length).subset
      fun _ hu => ⟨hu.1,hu.2.1⟩
    obtain ⟨x,⟨hx,hs,hf⟩,hmin⟩ := Set.exists_min_image bad
      (fun u => u.map OrderDual.toDual) hb ⟨w,rfl,le_rfl,hn⟩
    apply hf
    apply step
    rintro t ht (hl | ⟨hl,hm⟩)
    · exact ih t (show t.length < w.length from hl.trans_eq hx)
    · by_contra h
      exact (not_lt_of_ge (hmin t ⟨hl.trans hx,ht.trans hs,h⟩)) hm

end PeriodFactor.Harmonic
