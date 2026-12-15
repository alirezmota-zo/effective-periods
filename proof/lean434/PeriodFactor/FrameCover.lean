import PeriodFactor.LeftScale
import Mathlib.Algebra.Algebra.Subalgebra.Directed

/-!
# Finite capture in directed families of comparison algebras

A cover may be checked one generator at a time. Directedness then puts
a finite list of algebra elements in a common stage, even when we require
that stage to contain a specified subalgebra from the family.
-/

noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial
variable {k K I : Type*} [Field k] [Field K] [Algebra k K]

/-- A directed family of subalgebras generating the effective ring. -/
structure FrameCover (A : Subalgebra k K) (R : I → Subalgebra k K) : Prop where
  inside : ∀ i, R i ≤ A
  directed : Directed (· ≤ ·) R
  capture : A ≤ ⨆ i, R i

variable {A : Subalgebra k K} {R : I → Subalgebra k K}

theorem FrameCover.of_generators {E : Set K}
    (hin : ∀ i, R i ≤ A) (hd : Directed (· ≤ ·) R)
    (hA : A ≤ Algebra.adjoin k E) (hE : ∀ x ∈ E, ∃ i, x ∈ R i) :
    FrameCover A R := by
  refine ⟨hin,hd,hA.trans (Algebra.adjoin_le ?_)⟩
  intro x hx
  obtain ⟨i,hi⟩ := hE x hx
  exact le_iSup R i hi

/-- The family of finite collections of frame entries is automatically
directed. The second premise expresses capture in any algebra containing
all individual frames. -/
theorem FrameCover.adjoin_finset (D : I → Set K)
    (hin : ∀ i, D i ⊆ A)
    (hc : ∀ S : Subalgebra k K, (∀ i, D i ⊆ S) → A ≤ S) :
    FrameCover A (fun s : Finset I => Algebra.adjoin k (⋃ i ∈ s, D i)) := by
  classical
  have mono : Monotone (fun s : Finset I => Algebra.adjoin k (⋃ i ∈ s, D i)) := by
    intro s t hst
    apply Algebra.adjoin_mono
    exact Set.iUnion₂_mono' fun i hi => ⟨i,hst hi,Set.Subset.rfl⟩
  constructor
  · intro s
    exact Algebra.adjoin_le (Set.iUnion₂_subset fun i _ => hin i)
  · intro s t
    exact ⟨s ∪ t,mono Finset.subset_union_left,mono Finset.subset_union_right⟩
  · apply hc
    intro i x hx
    apply le_iSup (fun s : Finset I => Algebra.adjoin k (⋃ j ∈ s, D j)) {i}
    exact Algebra.subset_adjoin (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_singleton_self i,hx⟩)

theorem FrameCover.eq_iSup (h : FrameCover A R) : A = ⨆ i, R i :=
  le_antisymm h.capture (iSup_le h.inside)

theorem FrameCover.mem [Nonempty I] (h : FrameCover A R) (x : A) :
    ∃ i, (x : K) ∈ R i := by
  have hx : (x : K) ∈ (↑(iSup R) : Set K) := h.capture x.property
  rw [Subalgebra.coe_iSup_of_directed h.directed] at hx
  exact Set.mem_iUnion.mp hx

theorem FrameCover.finite_above (h : FrameCover A R) (i : I) (s : Finset A) :
    ∃ j, R i ≤ R j ∧ ∀ x ∈ s, (x : K) ∈ R j := by
  classical
  letI : Nonempty I := ⟨i⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨i,le_rfl,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨j,hij,hj⟩ := ih
    obtain ⟨l,hl⟩ := h.mem x
    obtain ⟨m,hjm,hlm⟩ := h.directed j l
    refine ⟨m,hij.trans hjm,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hlm hl
    · exact hjm (hj y hy)

theorem FrameCover.finite [Nonempty I] (h : FrameCover A R) (s : Finset A) :
    ∃ j, ∀ x ∈ s, (x : K) ∈ R j := by
  obtain ⟨j,_,hj⟩ := h.finite_above (Classical.arbitrary I) s
  exact ⟨j,hj⟩

/-- The comparison matrix may contain extra blocks beyond those needed for S. -/
def ScaledFrame (A : Subalgebra k K) (τ : A) (S : Subalgebra k K) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (B L P R : Matrix ι ι K) (w : ι → ℕ) (i : ι),
    (∀ j l, B j l ∈ A) ∧ S ≤ Algebra.adjoin k (Set.range (flat B)) ∧
    B i i = (τ : K) ∧ P*R = 1 ∧
    (∀ j l, (R*L) j l = (2 : K)^(w j) * R j l) ∧
    (∀ l, L i l = if l = i then 2 else 0) ∧
    (∀ Q : Matrix ι ι k, Point (flat B) (flat Q) →
      ∀ p : MvPolynomial (ι × ι) k, aeval (flat B) p = 0 →
        aeval (flat (L * Q.map (algebraMap k K))) p = 0)

theorem FrameCover.leftScalesAbove {τ : A} (h : FrameCover A R) (i : I)
    (hframe : ∀ j, R i ≤ R j → ScaledFrame A τ (R j)) : LeftScales A τ := by
  intro s
  obtain ⟨j,hij,hs⟩ := h.finite_above i s
  obtain ⟨ι,fi,di,B,L,P,U,w,l,hB,hj,hm⟩ := hframe j hij
  exact ⟨ι,fi,di,B,L,P,U,w,l,hB,fun z hz => hj (hs z hz),hm⟩

theorem FrameCover.leftScales [Nonempty I] {τ : A} (h : FrameCover A R)
    (hframe : ∀ j, ScaledFrame A τ (R j)) : LeftScales A τ :=
  h.leftScalesAbove (Classical.arbitrary I) (fun j _ => hframe j)

/-- A matrix containing the two distinguished rows and a chosen stage. -/
def RowFrame (A : Subalgebra k K) (t y : A) (S : Subalgebra k K) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (B : Matrix ι ι K) (i j : ι),
    IsUnit B ∧ i ≠ j ∧ TwoRows B i j ∧ B i i = (t : K) ∧ B j i = (y : K) ∧
    (∀ l, flat B l ∈ A) ∧ S ≤ Algebra.adjoin k (Set.range (flat B)) ∧ Ternary k B

theorem FrameCover.coverAbove {t y : A} (h : FrameCover A R) (i : I)
    (hframe : ∀ j, R i ≤ R j → RowFrame A t y (R j)) : Cover A t y := by
  classical
  intro a c e
  obtain ⟨j,hij,hs⟩ := h.finite_above i {a,c,e}
  obtain ⟨ι,fi,di,B,u,v,hu,hne,hr,ht,hy,hB,hj,hm⟩ := hframe j hij
  exact ⟨ι,fi,di,B,u,v,hu,hne,hr,ht,hy,hB,hj (hs a (by simp)),
    hj (hs c (by simp)),hj (hs e (by simp)),hm⟩

theorem FrameCover.cover [Nonempty I] {t y : A} (h : FrameCover A R)
    (hframe : ∀ j, RowFrame A t y (R j)) : Cover A t y :=
  h.coverAbove (Classical.arbitrary I) (fun j _ => hframe j)

end PeriodFactor.FiniteMotion
