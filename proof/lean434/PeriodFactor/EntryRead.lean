import PeriodFactor.ConjugateEntry

/-!
# Reading a single matrix entry by a scalar functional

At a fixed positive gap the off-diagonal terms coming from multiplication
by B either vanish already or meet a strictly smaller gap. A functional
annihilating the algebra of lower entries therefore reads precisely the
desired weighted coordinate. Membership in an algebra containing the input
row holds for arbitrary scalar functionals.
-/

namespace PeriodFactor.Moving

variable {ι A k : Type*} [CommRing A] [Field k] [Algebra k A] [Fintype ι]
    {w : ι → ℕ} {B C W : Matrix ι ι A}

/-- No vanishing condition on the functional is needed for row stability. -/
theorem read_row_mem (R : Subalgebra k A) (l : A →ₗ[k] k) (M : Matrix ι ι A)
    {i : ι} (row : ∀ u, B i u ∈ R) (j : ι) :
    (B * M.map ((algebraMap k A) ∘ l)) i j ∈ R := by
  rw [Matrix.mul_apply]
  exact R.sum_mem fun u _ => R.mul_mem (row u) (R.algebraMap_mem (l (M u j)))

variable [DecidableEq ι]

/-- The output in columns of strictly smaller gap belongs to S before
the scalar functional is applied. -/
theorem conjugate_smaller (S : Subalgebra k A) (hB : Upper w B) (b : ∀ i, B i i = 1)
    (hc : C*B = 1) (hW : Upper w W) (d : ∀ i, W i i = (w i : A))
    (hw : ∀ u v, W u v ∈ S) {i j : ι}
    (small : ∀ u v, w u < w v → w v - w u < w j - w i → B u v ∈ S)
    (u : ι) (hu : w i < w u) : (C*W*B) u j ∈ S := by
  rcases lt_or_ge (w u) (w j) with h|h
  · have hs := conjugate_entry S hB b hc hW d hw h
      (fun a t hat hk => small a t hat (by omega))
    have hm := S.mul_mem (S.sub_mem (S.natCast_mem (w u)) (S.natCast_mem (w j)))
      (small u j h (by omega))
    simpa only [sub_add_cancel] using S.add_mem hs hm
  · rw [conjugate_block hB b hc hW d u j h]
    split
    · exact S.natCast_mem _
    · exact S.zero_mem

theorem read_entry (S : Subalgebra k A) (hB : Upper w B) (b : ∀ i, B i i = 1)
    (hc : C*B = 1) (hW : Upper w W) (d : ∀ i, W i i = (w i : A))
    (hw : ∀ u v, W u v ∈ S) {i j : ι} (h : w i < w j)
    (small : ∀ u v, w u < w v → w v - w u < w j - w i → B u v ∈ S)
    (l : A →ₗ[k] k) (hl : ∀ x ∈ S, l x = 0) :
    (B * (C*W*B).map ((algebraMap k A) ∘ l)) i j =
      algebraMap k A (l (((w i : A) - (w j : A)) * B i j)) := by
  have he := hl _ (conjugate_entry S hB b hc hW d hw h small)
  rw [map_sub,sub_eq_zero] at he
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · rw [b,one_mul,Matrix.map_apply,Function.comp_apply,he]
  · intro u _ hu
    rcases lt_or_ge (w i) (w u) with hm|hm
    · rw [Matrix.map_apply,Function.comp_apply,
        hl _ (conjugate_smaller S hB b hc hW d hw small u hm),map_zero,mul_zero]
    · rw [hB i u (Ne.symm hu) hm,zero_mul]
  · simp

theorem read_scalar_entry (S : Subalgebra k A) (hB : Upper w B) (b : ∀ i, B i i = 1)
    (hc : C*B = 1) (hW : Upper w W) (d : ∀ i, W i i = (w i : A))
    (hw : ∀ u v, ∃ z : k, W u v = algebraMap k A z) {i j : ι} (h : w i < w j)
    (small : ∀ u v, w u < w v → w v - w u < w j - w i → B u v ∈ S)
    (l : A →ₗ[k] k) (hl : ∀ x ∈ S, l x = 0) :
    (B * (C*W*B).map ((algebraMap k A) ∘ l)) i j =
      algebraMap k A (l (((w i : A) - (w j : A)) * B i j)) := by
  refine read_entry S hB b hc hW d ?_ h small l hl
  intro u v
  obtain ⟨z,hz⟩ := hw u v
  rw [hz]
  exact S.algebraMap_mem z

end PeriodFactor.Moving
