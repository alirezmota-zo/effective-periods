import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A basis simultaneously adapted to an increasing sequence of subspaces

No stage is assumed finite-dimensional. The union of the subspaces need not
be the whole space. Indices outside that union are assigned degree zero but
never appear in an expansion of an element of one of the subspaces.
-/
namespace PeriodFactor
open Submodule

universe u
variable {k : Type*} {D : Type u} [Field k] [AddCommGroup D] [Module k D]

private theorem nested_sets (U : ℕ → Submodule k D) (hU : Monotone U) :
    ∃ s : ℕ → Set D, Monotone s ∧
      ∀ n, s n ⊆ U n ∧ LinearIndepOn k id (s n) ∧ span k (s n) = U n := by
  classical
  let B (n : ℕ) := {s : Set D // s ⊆ U n ∧ LinearIndepOn k id s ∧ span k s = U n}
  have h0 : Nonempty (B 0) := by
    obtain ⟨s,hs,hspan,hind⟩ := exists_linearIndependent k (U 0 : Set D)
    exact ⟨⟨s,hs,hind,hspan.trans (span_eq _)⟩⟩
  have hs (n : ℕ) (s : B n) : ∃ t : B (n+1), s.val ⊆ t.val := by
    have hst : s.val ⊆ U (n+1) := fun _ hx => hU (Nat.le_succ n) (s.property.1 hx)
    have hl := s.property.2.1
    exact ⟨⟨hl.extend hst, hl.extend_subset hst, hl.linearIndepOn_extend hst,
      (hl.span_extend_eq_span hst).trans (span_eq _)⟩, hl.subset_extend hst⟩
  let b : ∀ n, B n := Nat.rec (motive := B) (Classical.choice h0)
    (fun n p => (hs n p).choose)
  refine ⟨fun n => (b n).val,monotone_nat_of_le_succ ?_,fun n => (b n).property⟩
  intro n
  exact (hs n (b n)).choose_spec

/-- One basis works at every level. Its indices carry the least level at
which they appear, whenever such a level exists. -/
theorem adapted_basis (U : ℕ → Submodule k D) (hU : Monotone U) :
    ∃ (ι : Type u) (b : Module.Basis ι k D) (d : ι → ℕ),
      (∀ i n, b i ∈ U n → d i ≤ n) ∧
      (∀ i n x, x ∈ U n → b.repr x i ≠ 0 → b i ∈ U n) ∧
      (∀ i n, b i ∈ U n → b i ∈ U (d i)) := by
  classical
  obtain ⟨s,hs,hs'⟩ := nested_sets U hU
  have h : LinearIndepOn k id (⋃ n, s n) :=
    linearIndepOn_iUnion_of_directed hs.directed_le (fun n => (hs' n).2.1)
  let ι := ↥(h.extend (Set.subset_univ _))
  let b : Module.Basis ι k D := Module.Basis.extend h
  let d := fun i : ι => if p : ∃ n, b i ∈ U n then Nat.find p else 0
  refine ⟨ι,b,d,?_,?_,?_⟩
  · intro i n hn
    have p : ∃ n, b i ∈ U n := ⟨n,hn⟩
    dsimp only [d]
    rw [dif_pos p]
    exact Nat.find_min' p hn
  · intro i n x hx hne
    by_contra hi
    apply hne
    rw [← (hs' n).2.2] at hx
    change b.coord i x = 0
    refine Submodule.span_induction (p := fun z _ => b.coord i z = 0) ?_ ?_ ?_ ?_ hx
    · intro z hz
      have hz' := Module.Basis.subset_extend h (Set.mem_iUnion.mpr ⟨n,hz⟩)
      let j : ι := ⟨z,hz'⟩
      have he : b j = z := Module.Basis.extend_apply_self h j
      have hij : i ≠ j := by
        intro hji
        apply hi
        rw [hji,he]
        exact (hs' n).1 hz
      rw [← he,Module.Basis.coord_apply,b.repr_self,Finsupp.single_eq_of_ne hij]
    · exact map_zero _
    · intro a b _ _ ha hb
      rw [map_add,ha,hb,add_zero]
    · intro r a _ ha
      rw [map_smul,ha,smul_zero]
  · intro i n hn
    have p : ∃ n, b i ∈ U n := ⟨n,hn⟩
    dsimp only [d]
    rw [dif_pos p]
    exact Nat.find_spec p

end PeriodFactor
