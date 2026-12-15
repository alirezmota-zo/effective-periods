import PeriodFactor.Atomic

/-!
# Simultaneous bounds for any finite list of period expressions
-/
noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial
variable {k K I : Type*} [Field k] [Field K] [Algebra k K]

namespace WeightFrame
abbrev Expr (F : WeightFrame k K) := MvPolynomial (F.ix × F.ix) k

def Presents (F : WeightFrame k K) (a : K) (d : ℕ) : Prop :=
  ∃ p : F.Expr, aeval (flat F.B) p = a ∧ F.DegreeLE p d

theorem Extends.presents {F J : WeightFrame k K} (e : F.Extends J) {a : K} {d : ℕ}
    (h : F.Presents a d) : J.Presents a d := by
  obtain ⟨p,hp,hd⟩ := h
  obtain ⟨i,hi,he⟩ := e
  refine ⟨rename i p,by rw [aeval_rename,hi,hp],fun g => ?_⟩
  obtain ⟨u,hu⟩ := he g
  rw [aeval_rename,hu]
  exact hd u

theorem curve_eq [Infinite K] (F : WeightFrame k K) (g : F.G) {p q : F.Expr}
    (e : aeval (flat F.B) p = aeval (flat F.B) q) :
    aeval (F.curve g) p = aeval (F.curve g) q := by
  rw [← sub_eq_zero,← map_sub]
  exact F.orbit.path F.total _ g.property _ (by rw [map_sub,e,sub_self])

end WeightFrame

namespace WeightTower
variable {A : Subalgebra k K} {F : I → WeightFrame k K} [Nonempty I] (H : WeightTower A F)
include H

theorem individually (a : A) : ∃ d, ∃ i, (F i).Presents (a : K) d := by
  obtain ⟨i,hi⟩ := H.frames.mem a
  rw [WeightFrame.stage,Algebra.adjoin_range_eq_range_aeval] at hi
  obtain ⟨p,hp⟩ := hi
  obtain ⟨d,hd⟩ := (F i).bounded p
  exact ⟨d,i,p,hp,hd⟩

theorem common {B : A → ℕ} (h : ∀ a : A, ∃ i, (F i).Presents (a : K) (B a))
    (s : Finset A) : ∃ i, ∀ a ∈ s, (F i).Presents (a : K) (B a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary I,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := h a
    obtain ⟨l,hil,hjl⟩ := H.joint i j
    refine ⟨l,fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hjl.presents hj
    · exact hil.presents (hi z hz)

theorem expressions {B : A → ℕ} (h : ∀ a : A, ∃ i, (F i).Presents (a : K) (B a))
    (s : Finset A) : ∃ i, ∃ p : A → (F i).Expr, ∀ a ∈ s,
      aeval (flat (F i).B) (p a) = (a : K) ∧ (F i).DegreeLE (p a) (B a) := by
  classical
  obtain ⟨i,hi⟩ := H.common h s
  have he (a : A) : ∃ p : (F i).Expr, a ∈ s →
      aeval (flat (F i).B) p = (a : K) ∧ (F i).DegreeLE p (B a) := by
    by_cases ha : a ∈ s
    · obtain ⟨p,hp⟩ := hi a ha
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun h' => (ha h').elim⟩
  choose p hp using he
  exact ⟨i,p,hp⟩

end WeightTower
end PeriodFactor.FiniteMotion
