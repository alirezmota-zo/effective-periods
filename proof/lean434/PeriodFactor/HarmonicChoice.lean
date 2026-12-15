import PeriodFactor.Application

/-!
# Selecting numerical generators modulo lower weights

At each weight, take a maximal independent family in the vector space
quotient by the algebra generated at earlier weights. Indexing the family
by the original generators simultaneously chooses representatives and
makes the quotient map injective on those representatives.
-/

noncomputable section
namespace PeriodFactor.Numbers

/-- The seed algebra enlarged by all generators of strictly smaller weight. -/
def lowerWeights (S : Set ℂ) (r : ℕ → Set ℂ) (n : ℕ) : Subalgebra k ℂ :=
  Algebra.adjoin k (S ∪ ⋃ m < n, r m)

/-- The vector space projection, without giving the quotient a ring structure. -/
abbrev weightProjection (S : Set ℂ) (r : ℕ → Set ℂ) (n : ℕ) :=
  (lowerWeights S r n).toSubmodule.mkQ

structure Selection (S : Set ℂ) (r : ℕ → Set ℂ) where
  B : ℕ → Set ℂ
  sub : ∀ n, B n ⊆ r n
  indep : ∀ n, LinearIndepOn k (weightProjection S r n) (B n)
  spans : ∀ n, weightProjection S r n '' r n ⊆
    Submodule.span k (weightProjection S r n '' B n)

/-- Extend the empty family in each quotient, retaining the original indices. -/
theorem Selection.exists (S : Set ℂ) (r : ℕ → Set ℂ) : Nonempty (Selection S r) := by
  have step (n : ℕ) := exists_linearIndepOn_extension
    (linearIndepOn_empty k (weightProjection S r n)) (Set.empty_subset (r n))
  choose B hB using step
  exact ⟨⟨B,fun n => (hB n).1,fun n => (hB n).2.2.2,fun n => (hB n).2.2.1⟩⟩

namespace Selection
variable {S : Set ℂ} {r : ℕ → Set ℂ} (D : Selection S r)

theorem indep_image (n : ℕ) :
    LinearIndepOn k id (weightProjection S r n '' D.B n) :=
  (D.indep n).id_image

theorem injOn (n : ℕ) : Set.InjOn (weightProjection S r n) (D.B n) :=
  (D.indep n).injOn

theorem outside {n : ℕ} {x : ℂ} (hx : x ∈ D.B n) : x ∉ lowerWeights S r n := by
  intro h
  exact (D.indep n).ne_zero hx ((Submodule.Quotient.mk_eq_zero (lowerWeights S r n).toSubmodule).mpr h)

theorem disjoint {m n : ℕ} (hm : m < n) : Disjoint (D.B m) (D.B n) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply D.outside hy
  exact Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.mpr
    ⟨m,Set.mem_iUnion.mpr ⟨hm,D.sub m hx⟩⟩))

/-- The original generators can be recovered in any subalgebra containing
the seed and the selected representatives. -/
theorem generate (U : Subalgebra k ℂ) (hS : S ⊆ U) (hB : ∀ n, D.B n ⊆ U) :
    ∀ n, r n ⊆ U := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have lower : lowerWeights S r n ≤ U := by
      apply Algebra.adjoin_le
      rintro x (hx | hx)
      · exact hS hx
      · obtain ⟨m,hx⟩ := Set.mem_iUnion.mp hx
        obtain ⟨hm,hx⟩ := Set.mem_iUnion.mp hx
        exact ih m hm hx
    have hspan : Submodule.span k (weightProjection S r n '' D.B n) ≤
        U.toSubmodule.map (weightProjection S r n) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hB n hx,rfl⟩
    intro x hx
    have hx' : x ∈ Submodule.comap (weightProjection S r n)
        (U.toSubmodule.map (weightProjection S r n)) :=
      hspan (D.spans n ⟨x,hx,rfl⟩)
    rw [weightProjection,Submodule.comap_map_mkQ,
      sup_eq_right.mpr (Subalgebra.toSubmodule.monotone lower)] at hx'
    exact hx'

end Selection
end PeriodFactor.Numbers
