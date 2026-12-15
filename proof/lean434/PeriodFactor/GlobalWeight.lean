import PeriodFactor.CompactDegree
import PeriodFactor.CommonBound
import PeriodFactor.Simultaneous

/-!
# One multiplicative degree for the whole directed union

The common-frame argument transports upper bounds only.
A single chosen curve witnesses any finite list of constraints.
-/
noncomputable section
namespace PeriodFactor.FiniteMotion.WeightTower
open MvPolynomial
variable {k K I : Type*} [Field k] [Field K] [Algebra k K]
    {A : Subalgebra k K} {F : I → WeightFrame k K} [Nonempty I] (H : WeightTower A F)
    [IsAlgClosed k] [Infinite K]
include H

theorem fit {B : A → ℕ} (h : ∀ a : A, ∃ i, (F i).Presents (a : K) (B a))
    (s : Finset A) : ∃ d, FitsDegree B s d := by
  classical
  obtain ⟨i,p,hp⟩ := H.expressions h s
  obtain ⟨g,hg⟩ := (F i).simultaneous (s.image p)
  let f := fun a => aeval ((F i).curve g) (p a)
  let d (a : A) := if a ∈ s then (f a).natDegree else 0
  have de {a} (ha : a ∈ s) : d a = (f a).natDegree := if_pos ha
  have fn {a} (ha : a ∈ s) (hn : a ≠ 0) : f a ≠ 0 := by
    apply (hg _ (Finset.mem_image_of_mem p ha)).1
    rw [(hp a ha).1]
    exact fun h => hn (Subtype.ext h)
  refine ⟨d,?_,?_,?_,?_⟩
  · intro a
    by_cases ha : a ∈ s
    · rw [de ha]
      exact (hp a ha).2 g
    · simp [d,ha]
  · intro a ha hn hu
    rw [de ha]
    apply (hg _ (Finset.mem_image_of_mem p ha)).2
    intro c hc
    have e : a = algebraMap k A c := Subtype.ext ((hp a ha).1.symm.trans hc)
    have hz : c ≠ 0 := by intro h0; exact hn (by rw [e,h0,map_zero])
    exact hu (e.symm ▸ (isUnit_iff_ne_zero.mpr hz).map (algebraMap k A))

  · intro a ha b hb hab hn
    have eq : f (a*b) = f a * f b := by
      unfold f
      rw [← map_mul]
      apply WeightFrame.curve_eq
      rw [map_mul,(hp _ hab).1,(hp _ ha).1,(hp _ hb).1]
      rfl
    rw [de ha,de hb,de hab,eq,Polynomial.natDegree_mul
      (fn ha (left_ne_zero_of_mul hn)) (fn hb (right_ne_zero_of_mul hn))]
  · intro a ha b hb hab
    have eq : f (a+b) = f a + f b := by
      unfold f
      rw [← map_add]
      apply WeightFrame.curve_eq
      rw [map_add,(hp _ hab).1,(hp _ ha).1,(hp _ hb).1]
      rfl
    rw [de ha,de hb,de hab,eq]
    exact Polynomial.natDegree_add_le _ _

/-- One degree simultaneously respects every presentation bound. -/
theorem degree :
    ∃ D : PositiveDegree A, ∀ (a : A) (d : ℕ) (i : I), (F i).Presents (a : K) d →
      D.deg a ≤ d := by
  classical
  let B (a : A) := Nat.find (H.individually a)
  have h (a : A) : ∃ i, (F i).Presents (a : K) (B a) := Nat.find_spec (H.individually a)
  obtain ⟨D,hD⟩ := positive_degree B (H.fit h)
  exact ⟨D,fun a _ i e => (hD a).trans (Nat.find_min' (H.individually a) ⟨i,e⟩)⟩

end PeriodFactor.FiniteMotion.WeightTower
