import PeriodFactor.HarmonicMix
import PeriodFactor.HarmonicInduction
import PeriodFactor.HarmonicLeast

/-!
# Lyndon generators via numerical stuffle

The alphabet is ordered in decreasing natural order, with proper prefixes
smaller. This puts the first letter of the least nonempty suffix above
one whenever the original index is admissible. An exchange argument for
interleavings gives the triangular step of the reduction.
-/

noncomputable section
namespace PeriodFactor.Harmonic
open Numbers

private theorem mix_append (x y : List ℕ) : Mix x y (x ++ y) := by
  induction x with
  | nil =>
    rw [List.nil_append]
    induction y with
    | nil => exact .nil
    | cons b v ih => exact .right b ih
  | cons a u ih => exact .left a ih

private theorem dual_cons_le {a b : ℕ} {x y : List ℕ}
    (h : dualWord (a::x) ≤ dualWord (b::y)) :
    OrderDual.toDual a < OrderDual.toDual b ∨ a = b ∧ dualWord x ≤ dualWord y := by
  rcases lt_or_eq_of_le h with h | h
  · rcases List.cons_lt_cons_iff.mp h with h | ⟨he,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨he,h.le⟩
  · exact Or.inr ⟨(List.cons.inj h).1, (List.cons.inj h).2.le⟩

/-- Transfer a pending prefix from one input to the other. If the
next letters coincide, defer their exchange until the first unequal
letter or until the pending prefix has been consumed. -/
private theorem exchange {q x y t : List ℕ} (hxy : dualWord y ≤ dualWord x)
    (ht : Mix (q ++ x) y t) : ∃ u, Mix x (q ++ y) u ∧ dualWord t ≤ dualWord u := by
  cases q with
  | nil => exact ⟨t,ht,le_rfl⟩
  | cons a q =>
    rw [List.cons_append] at ht
    cases ht with
    | left _ hs =>
      obtain ⟨u,hu,hle⟩ := exchange hxy hs
      exact ⟨a::u,.right a hu,List.cons_le_cons _ hle⟩
    | @right _ v s b hs =>
      cases x with
      | nil =>
        have hlt : dualWord [] < dualWord (b::v) := List.Lex.nil
        exact (hlt.not_ge hxy).elim
      | cons c x =>
        rcases dual_cons_le hxy with h | ⟨rfl,h⟩
        · exact ⟨_,.left c (mix_append _ _), le_of_lt (List.Lex.rel h)⟩
        · have e : Mix (((a::q) ++ [b]) ++ x) v s := by simpa using hs
          obtain ⟨u,hu,hle⟩ := exchange h e
          rw [List.append_assoc] at hu
          exact ⟨b::u,.left b hu,List.cons_le_cons _ hle⟩
termination_by t.length

private theorem take_larger {a : ℕ} {x y t : List ℕ} (h : dualWord y ≤ dualWord (a::x))
    (ht : Mix (a::x) y t) : ∃ u, Mix x y u ∧ dualWord t ≤ dualWord (a::u) := by
  cases ht with
  | left _ hs => exact ⟨_,hs,le_rfl⟩
  | @right _ v s b hs =>
    rcases dual_cons_le h with h | ⟨he,hlt⟩
    · exact ⟨_,mix_append _ _,le_of_lt (List.Lex.rel h)⟩
    · subst b
      obtain ⟨u,hu,hle⟩ := exchange (q := [a]) hlt hs
      exact ⟨u,hu,List.cons_le_cons _ hle⟩

theorem Mix.le_append {x y t : List ℕ} (ht : Mix x y t)
    (hy : ∀ s : List ℕ, s <:+ x → s ≠ [] → dualWord y ≤ dualWord s) :
    dualWord t ≤ dualWord (x ++ y) := by
  induction x generalizing t with
  | nil =>
    have e : ∀ {v s}, Mix [] v s → s = v := by
      intro v s h
      induction v generalizing s with
      | nil => cases h; rfl
      | cons b v ih =>
        cases h with
        | right _ hs => rw [ih hs]
    rw [e ht,List.nil_append]
  | cons a x ih =>
    obtain ⟨u,hu,hle⟩ := take_larger (hy _ List.suffix_rfl (by simp)) ht
    have hu' := ih hu fun s hs => hy s (hs.trans (List.suffix_cons a x))
    exact hle.trans (List.cons_le_cons _ hu')

theorem Z_stuff {x y : List ℕ} (hx : Adm x) (hy : Adm y) :
    Z x * Z y = total (stuff x y) := by
  have h := (H_tendsto (summable_A hx)).mul (H_tendsto (summable_A hy))
  simp only [stuff_H] at h
  exact tendsto_nhds_unique h (tendsto_terms (l := stuff x y)
    (fun _ ht => summable_A (stuff_adm hx hy ht)))

/-- Each reduction preserves the weight and depth bounds. This works
inside any complex subalgebra over the algebraic numbers. -/
theorem Z_mem_of_lyndon (S : Subalgebra k ℂ) (w : List ℕ) (hw : Adm w)
    (hS : ∀ t : List ℕ, t.sum ≤ w.sum → t.length ≤ w.length → Adm t → Lyndon t →
      (Z t : ℂ) ∈ S) : (Z w : ℂ) ∈ S := by
  induction w using word_induction with
  | step w ih =>
    by_cases he : w = []
    · subst w
      have hz : Z [] = 1 := by simp [Z,A]
      rw [hz,Complex.ofReal_one]
      exact S.one_mem
    by_cases hl : Lyndon w
    · exact hS w le_rfl le_rfl hw hl
    obtain ⟨x,y,rfl,hx,hy,hax,hay,hyx⟩ := lyndon_split hw he hl
    have reduce (t : List ℕ) (ht : Adm t) (hs : t.sum ≤ x.sum + y.sum)
        (hr : t.length < x.length + y.length ∨ t.length = x.length + y.length ∧
          dualWord t < dualWord (x ++ y)) : (Z t : ℂ) ∈ S := by
      rw [← List.sum_append] at hs
      rw [← List.length_append] at hr
      have hd : t.length ≤ (x ++ y).length := hr.elim (·.le) (·.1.le)
      exact ih t hs hr ht (fun u hu hd' => hS u (hu.trans hs) (hd'.trans hd))
    apply mem_of_total S _ (stuff x y) (append_mem_stuff x y)
    · rw [← Z_stuff hax hay,Complex.ofReal_mul]
      have hx' := List.length_pos_iff_ne_nil.mpr hx
      have hy' := List.length_pos_iff_ne_nil.mpr hy
      exact S.mul_mem (reduce x hax (by omega) (Or.inl (by omega)))
        (reduce y hay (by omega) (Or.inl (by omega)))
    · intro t ht hne
      obtain ⟨hs,hd⟩ := stuff_bounds ht
      apply reduce t (stuff_adm hax hay ht) hs.le
      rcases hd with h | ⟨e,hm⟩
      · exact Or.inl h
      · refine Or.inr ⟨e,lt_of_le_of_ne (hm.le_append hyx) ?_⟩
        intro heq
        apply hne
        simpa [dualWord] using congrArg (List.map OrderDual.ofDual) heq

/-- Numerical equality of algebras, without any freeness assertion. -/
theorem zetaLog_eq_lyndon :
    zetaLog = Algebra.adjoin k (harmonicValues Lyndon) := by
  refine le_antisymm ?_ (harmonic_le_zetaLog _)
  rw [zetaLog_eq_harmonic]
  apply Algebra.adjoin_le
  rintro z (h | ⟨w,hw,_,rfl⟩)
  · exact Algebra.subset_adjoin (s := harmonicValues Lyndon) (Or.inl h)
  · exact Z_mem_of_lyndon _ w hw (fun t _ _ ht hl =>
      Algebra.subset_adjoin (s := harmonicValues Lyndon) (Or.inr ⟨t,ht,hl,rfl⟩))

end PeriodFactor.Harmonic
