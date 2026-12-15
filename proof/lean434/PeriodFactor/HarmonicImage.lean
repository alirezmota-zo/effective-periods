import PeriodFactor.Target

/-!
# Images of numerical polynomial presentations

For a set of generators lying in the period algebra, the subtype family
has exactly the chosen complex values. Adjoining the Tate period gives
the image of evaluation. Additional generators can then be used to span
the straight-segment algebra.
-/
noncomputable section
namespace PeriodFactor.Numbers
open MvPolynomial

theorem range_present_eq {σ : Type} (y : σ → P) :
    (P.val.comp (present k tau y)).range =
      Algebra.adjoin k (insert (tau : ℂ) (Set.range (P.val ∘ y))) := by
  rw [aeval_unique (P.val.comp (present k tau y)),← Algebra.adjoin_range_eq_range_aeval]
  congr 1
  ext z
  constructor
  · rintro ⟨(_ | i),rfl⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨i,by simp⟩
  · rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨none,by simp⟩
    · exact ⟨some i,by simp⟩

def family (L : Set ℂ) (hL : L ⊆ P) (i : ↥L) : P := ⟨i.val,hL i.property⟩

theorem family_range (L : Set ℂ) (hL : L ⊆ P) :
    Set.range (P.val ∘ family L hL) = L := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact i.property
  · intro hz
    exact ⟨⟨z,hz⟩,rfl⟩

theorem family_mem (L : Set ℂ) (hL : L ⊆ P) (x : P) :
    x ∈ Set.range (family L hL) ↔ (x : ℂ) ∈ L := by
  constructor
  · rintro ⟨i,rfl⟩
    exact i.property
  · intro hx
    exact ⟨⟨x,hx⟩,rfl⟩

theorem range_present_family (L : Set ℂ) (hL : L ⊆ P) :
    (P.val.comp (present k tau (family L hL))).range =
      Algebra.adjoin k (insert (tau : ℂ) L) := by
  rw [range_present_eq,family_range]

theorem iterated_eq_adjoin_union {R T : Set ℂ}
    (hR : R ⊆ zetaLog) (hT : T ⊆ iterated)
    (hz : zetaLog = Algebra.adjoin k (insert (tau : ℂ) R))
    (hs : ∀ S : Subalgebra k ℂ, zetaLog ≤ S → T ⊆ S → segmentValues ⊆ S) :
    iterated = Algebra.adjoin k (insert (tau : ℂ) (R ∪ T)) := by
  let S := Algebra.adjoin k (insert (tau : ℂ) (R ∪ T))
  have hzS : zetaLog ≤ S := by
    rw [hz]
    exact Algebra.adjoin_mono (Set.insert_subset_insert Set.subset_union_left)
  have hTS : T ⊆ S := fun _ ht =>
    Algebra.subset_adjoin (s := insert (tau : ℂ) (R ∪ T)) (Or.inr (Or.inr ht))
  refine le_antisymm (Algebra.adjoin_le (Set.union_subset ?_ (hs S hzS hTS))) ?_
  · exact fun _ hv => hzS (Algebra.subset_adjoin hv)
  · apply Algebra.adjoin_le
    apply Set.insert_subset
    · exact zetaLog_le_iterated (Algebra.subset_adjoin (s := zetaLogValues) (Or.inl rfl))
    · exact Set.union_subset (fun _ hv => zetaLog_le_iterated (hR hv)) hT

end PeriodFactor.Numbers
