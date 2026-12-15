import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Finitely supported coordinates adapted to a well-ordered filtration

Independence modulo the lower subspace of each stage suffices to read all
the specified vectors at once. The ambient space need not be exhausted
by the filtration. Neither the stages nor the fibers need be finite.
-/

namespace PeriodFactor
open Submodule

variable {k M σ Λ : Type*} [Field k] [AddCommGroup M] [Module k M]
  [LinearOrder Λ] [WellFoundedLT Λ]

/-- Extend the union of all earlier bases to a basis of the current lower
subspace, then adjoin the prescribed independent vectors of this stage. -/
private theorem filtered_basis (L : Λ → Submodule k M) (hL : Monotone L)
    (g : Λ → Set M) (prev : ∀ t s, t < s → g t ⊆ L s)
    (h : ∀ s, LinearIndepOn k (L s).mkQ (g s)) :
    ∃ B : Set M, LinearIndepOn k id B ∧
      (∀ s, g s ⊆ B) ∧ ∀ s, ∃ b : Set M, b ⊆ B ∧ b ⊆ L s ∧ span k b = L s := by
  classical
  have choose_step (s : Λ) (u : Set M) :
      ∃ b : Set M, LinearIndepOn k id u → u ⊆ L s →
        LinearIndepOn k id (b ∪ g s) ∧ b ⊆ L s ∧ span k b = L s ∧ u ⊆ b := by
    by_cases hu : LinearIndepOn k id u ∧ u ⊆ L s
    · refine ⟨hu.1.extend hu.2, fun _ _ => ⟨?_,hu.1.extend_subset hu.2,
        (hu.1.span_extend_eq_span hu.2).trans (span_eq _),hu.1.subset_extend hu.2⟩⟩
      exact LinearIndepOn.union_id_of_quotient (hu.1.extend_subset hu.2)
        (hu.1.linearIndepOn_extend hu.2) (h s)
    · exact ⟨∅, fun hi hs => (hu ⟨hi,hs⟩).elim⟩
  choose step hstep using choose_step
  let wf : WellFounded ((· < ·) : Λ → Λ → Prop) := wellFounded_lt
  let F (s : Λ) (r : ∀ t, t < s → Set M) : Set M :=
    step s (⋃ t : {t // t < s}, r t t.property ∪ g t)
  let b : Λ → Set M := wf.fix (C := fun _ => Set M) F
  let B (s : Λ) := b s ∪ g s
  have good (s : Λ) : LinearIndepOn k id (B s) ∧ b s ⊆ L s ∧ span k (b s) = L s ∧
      ∀ t, t < s → B t ⊆ b s := by
    induction s using wf.induction with
    | h s ih =>
      let U (t : {t // t < s}) := B t
      have hu : Monotone U := by
        intro t u htu
        rcases htu.eq_or_lt with e | e
        · exact e ▸ le_rfl
        · exact ((ih u u.property).2.2.2 t e).trans Set.subset_union_left
      have hi := linearIndepOn_iUnion_of_directed hu.directed_le
        (fun t => (ih t t.property).1)
      have hs : (⋃ t, U t) ⊆ L s := by
        refine Set.iUnion_subset fun t => Set.union_subset ?_ (prev t s t.property)
        exact fun x hx => hL t.property.le ((ih t t.property).2.1 hx)
      have hb : b s = step s (⋃ t, U t) := wf.fix_eq (C := fun _ => Set M) F s
      have hr := hstep s _ hi hs
      rw [← hb] at hr
      exact ⟨hr.1,hr.2.1,hr.2.2.1,fun t ht =>
        (Set.subset_iUnion U ⟨t,ht⟩).trans hr.2.2.2⟩
  have hm : Monotone B := by
    intro t s hts
    rcases hts.eq_or_lt with e | e
    · exact e ▸ le_rfl
    · exact ((good s).2.2.2 t e).trans Set.subset_union_left
  refine ⟨⋃ s, B s,linearIndepOn_iUnion_of_directed hm.directed_le (fun s => (good s).1),
    fun s => Set.subset_union_right.trans (Set.subset_iUnion B s),fun s => ?_⟩
  exact ⟨b s,Set.subset_union_left.trans (Set.subset_iUnion B s),
    (good s).2.1,(good s).2.2.1⟩

/-- A single linear map with finitely supported values reads all coordinates
and kills the lower subspace in the corresponding component. -/
theorem filter_read (w : σ → Λ) (L : Λ → Submodule k M) (hL : Monotone L)
    (a : σ → M) (prev : ∀ j s, w j < s → a j ∈ L s)
    (h : ∀ s, LinearIndependent k (fun j : {j // w j = s} => (L s).mkQ (a j))) :
    ∃ q : M →ₗ[k] (σ →₀ k), (∀ j, q (a j) = Finsupp.single j 1) ∧
      ∀ i z, z ∈ L (w i) → q z i = 0 := by
  classical
  have hn (j : σ) : a j ∉ L (w j) := by
    intro hj
    exact (h (w j)).ne_zero ⟨j,rfl⟩ ((Quotient.mk_eq_zero _).mpr hj)
  have ha : Function.Injective a := by
    intro i j e
    rcases lt_trichotomy (w i) (w j) with hl | he | hg
    · exact (hn j (e ▸ prev i (w j) hl)).elim
    · exact congrArg Subtype.val ((h (w j)).injective
        (a₁ := ⟨i,he⟩) (a₂ := ⟨j,rfl⟩) (congrArg (L (w j)).mkQ e))
    · exact (hn i (e.symm ▸ prev j (w i) hg)).elim
  let g (s : Λ) := Set.range (fun j : {j // w j = s} => a j)
  have hp (t s : Λ) (ht : t < s) : g t ⊆ L s := by
    rintro _ ⟨j,rfl⟩
    exact prev j s (j.property.trans_lt ht)
  have hi (s : Λ) : LinearIndepOn k (L s).mkQ (g s) := by
    refine (linearIndepOn_range_iff ?_ _).mpr (h s)
    exact fun _ _ e => Subtype.ext (ha e)
  obtain ⟨B,hB,hg,hb⟩ := filtered_basis L hL g hp hi
  let v := Function.extend a (fun j => Finsupp.single j (1 : k)) (fun _ => 0)
  let b := Module.Basis.extend hB
  let q : M →ₗ[k] (σ →₀ k) := b.constr k (fun x => v x)
  have hq (x : M) (hx : x ∈ B) : q x = v x := by
    let i := (⟨x, Module.Basis.subset_extend hB hx⟩ : hB.extend (Set.subset_univ _))
    have he : b i = x := Module.Basis.extend_apply_self hB i
    exact (congrArg q he.symm).trans (b.constr_basis k _ i)
  have diag (j : σ) : q (a j) = Finsupp.single j 1 := by
    rw [hq _ (hg (w j) ⟨⟨j,rfl⟩,rfl⟩)]
    exact ha.extend_apply _ _ j
  refine ⟨q,diag,fun i z hz => ?_⟩
  obtain ⟨u,hu,hL',he⟩ := hb (w i)
  rw [← he] at hz
  refine Submodule.span_induction (p := fun x _ => q x i = 0) ?_ ?_ ?_ ?_ hz
  · intro x hx
    by_cases e : ∃ j, a j = x
    · obtain ⟨j,rfl⟩ := e
      have hne : i ≠ j := by
        rintro rfl
        exact hn _ (hL' hx)
      rw [diag,Finsupp.single_eq_of_ne hne]
    · rw [hq x (hu hx)]
      unfold v
      rw [Function.extend_apply' _ _ x e]
      rfl
  · change q 0 i = 0
    rw [map_zero]; rfl
  · intro x y _ _ hx hy
    rw [map_add,Finsupp.add_apply,hx,hy,add_zero]
  · intro c x _ hx
    rw [map_smul,Finsupp.smul_apply,hx,smul_zero]

end PeriodFactor
