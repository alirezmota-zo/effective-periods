import PeriodFactor.WeightFrame

/-!
# Bounded factorization from a directed system of effective matrices
-/
noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial
variable {k K I : Type*} [Field k] [Field K] [Algebra k K]

structure WeightTower (A : Subalgebra k K) (F : I → WeightFrame k K) : Prop where
  inside : ∀ i, (F i).stage ≤ A
  capture : A ≤ ⨆ i, (F i).stage
  joint : ∀ i j, ∃ l, (F i).Extends (F l) ∧ (F j).Extends (F l)

namespace WeightTower
variable {A : Subalgebra k K} {F : I → WeightFrame k K} (H : WeightTower A F)
include H

theorem frames : FrameCover A (fun i => (F i).stage) :=
  ⟨H.inside,fun i j => by
    obtain ⟨l,hi,hj⟩ := H.joint i j
    exact ⟨l,hi.stage_le,hj.stage_le⟩,H.capture⟩

theorem finite (i : I) (s : Finset A) :
    ∃ j, (F i).Extends (F j) ∧ ∀ a ∈ s, (a : K) ∈ (F j).stage := by
  obtain ⟨l,_,hl⟩ := H.frames.finite_above i s
  obtain ⟨j,hj,hm⟩ := H.joint i l
  exact ⟨j,hj,fun a ha => hm.stage_le (hl a ha)⟩

variable [Infinite K]

theorem cover (i : I) {p : MvPolynomial ((F i).ix × (F i).ix) k} {d : ℕ}
    (hd : (F i).DegreeLE p d) {a : A} (he : aeval (flat (F i).B) p = (a : K)) :
    ConeCover a d := by
  intro s
  obtain ⟨j,⟨e,hb,hm⟩,hj⟩ := H.finite i s
  refine ⟨(F j).ix × (F j).ix,inferInstance,flat (F j).B,detPoly (F j).ix k,
    rename e p,hj,?_,(F j).orbit.cone (F j).total _ _ ?_⟩
  · rw [aeval_rename,hb,he]
  intro g hg
  obtain ⟨u,hu⟩ := hm ⟨g,hg⟩
  change (aeval ((F j).curve ⟨g,hg⟩) (rename e p)).natDegree ≤ d
  rw [aeval_rename,hu]
  exact hd u

theorem exists_cover [Nonempty I] (a : A) : ∃ d, ConeCover a d := by
  obtain ⟨i,hi⟩ := H.frames.mem a
  rw [WeightFrame.stage,Algebra.adjoin_range_eq_range_aeval] at hi
  obtain ⟨p,hp⟩ := hi
  obtain ⟨d,hd⟩ := (F i).bounded p
  exact ⟨d,H.cover i hd hp⟩

variable [Nonempty I] [IsAlgClosed k]

theorem bounded {a : A} (ha : a ≠ 0) : ∃ d, FactorBound a d := by
  obtain ⟨d,h⟩ := H.exists_cover a
  exact ⟨d,h.bound ha⟩

theorem atomic {a : A} (ha : a ≠ 0) (hu : ¬ IsUnit a) :
    ∃ d, FactorBound a d ∧
      ∃ l : List A, l.prod = a ∧ (∀ b ∈ l, Irreducible b) ∧ l.length ≤ d := by
  obtain ⟨d,h⟩ := H.bounded ha
  exact ⟨d,h,h.atoms hu⟩

end WeightTower
end PeriodFactor.FiniteMotion
