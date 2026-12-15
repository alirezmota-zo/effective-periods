import PeriodFactor.Split
import PeriodFactor.JointMotion
import PeriodFactor.LocalSection

/-!
# Prime extension from independent finite matrix motions

Matrix witnesses on distinct finite sets need not fit together. On each
finite set the chosen matrices may fail to commute.
-/
noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial

variable {k A σ : Type*} [Field k] [CommRing A] [Algebra k A] [DecidableEq σ]
    {y : σ → A}

/-- Each finite set can be put in one algebra admitting the discrete motions. -/
def Stages (k : Type*) [Field k] {A σ : Type*} [CommRing A] [Algebra k A]
    [DecidableEq σ] (y : σ → A) : Prop :=
  ∀ s : Finset A, ∃ (R : Subalgebra k A) (hy : ∀ i, y i ∈ R),
    (∀ a ∈ s, a ∈ R) ∧ Stage k (fun i => (⟨y i,hy i⟩ : R))

variable [IsAlgClosed k] [CharZero k] [IsDomain A] [CharZero A] [Finite σ]

theorem Stages.sections (H : Stages k y) : Sections k y := by
  letI := Fintype.ofFinite σ
  intro s
  obtain ⟨R,hy,hs,hR⟩ := H s
  obtain ⟨G,hG,hx⟩ := partial_section hR.axes Finset.univ
  refine ⟨R,hy,(MvPolynomial.mapAlgHom R.val).comp G,hs,fun i => ?_,fun a => ?_⟩
  · rw [AlgHom.comp_apply, hx, if_pos (Finset.mem_univ i)]
    exact MvPolynomial.map_X _ _
  · have e := MvPolynomial.map_eval R.val.toRingHom (fun i => (⟨y i,hy i⟩ : R)) (G a)
    rw [hG] at e
    exact e.symm

theorem Stages.prime (H : Stages k y) (I : Ideal (MvPolynomial σ k)) [I.IsPrime] :
    (I.map (aeval y).toRingHom).IsPrime := H.sections.prime I

theorem Stages.survives (H : Stages k y) {p : MvPolynomial σ k} (hp : Prime p) :
    Prime (aeval y p) := H.sections.survives hp

theorem Stages.coordinate (H : Stages k y) (i : σ) : Prime (y i) := by
  simpa only [aeval_X] using H.survives (X_prime (i := i))

end PeriodFactor.FiniteMotion

