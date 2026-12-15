import PeriodFactor.PolynomialMatrix
import Mathlib.Algebra.MvPolynomial.Rename

/-! # Extending assignments on generators by finite polynomial relations

Each finite set of generators may have its own witness subalgebra and map.
Their domains need not be nested, and there is no compatibility condition
on the witnesses away from the prescribed generators.
-/

noncomputable section
namespace PeriodFactor.RelationMap
open MvPolynomial

/-- Preservation of all polynomial relations on finite subsets of the generators. -/
def Compatible (k : Type*) [Field k] {A B : Type*} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] {S : Set A} (y : S → B) : Prop :=
  ∀ (s : Finset S) (p : MvPolynomial (↥s) k),
    aeval (fun i : ↥s => i.val.val) p = 0 → aeval (fun i : ↥s => y i.val) p = 0

variable {k A B : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {S : Set A} {y : S → B}

theorem Compatible.all (h : Compatible k y) (p : MvPolynomial S k)
    (hp : aeval (fun i : S => i.val) p = 0) : aeval y p = 0 := by
  obtain ⟨s,q,rfl⟩ := p.exists_finset_rename
  rw [aeval_rename] at hp ⊢
  exact h s q hp

/-- Local maps into the target suffice to transport all finite relations. -/
theorem of_witnesses
    (H : ∀ s : Finset S, ∃ (D : Subalgebra k A) (mem : ∀ i : ↥s, i.val.val ∈ D)
      (f : D →ₐ[k] B), ∀ i : ↥s, f ⟨i.val.val, mem i⟩ = y i.val) :
    Compatible k y := by
  intro s p hp
  obtain ⟨D,m,f,hf⟩ := H s
  let x : ↥s → D := fun i => ⟨i.val.val, m i⟩
  have e : aeval x p = 0 := by
    apply Subtype.ext
    change D.val (aeval x p) = D.val 0
    rw [comp_aeval_apply, map_zero]
    exact hp
  have he := congrArg f e
  rw [comp_aeval_apply, map_zero] at he
  exact (congrArg (fun w : ↥s → B => aeval w p) (funext hf)).symm.trans he

/-- The same criterion for finite sets admitting maps on the whole source. -/
theorem of_maps
    (H : ∀ s : Finset S, ∃ f : A →ₐ[k] B, ∀ i : ↥s, f i.val.val = y i.val) :
    Compatible k y := by
  apply of_witnesses
  intro s
  obtain ⟨f,hf⟩ := H s
  exact ⟨⊤,fun _ => trivial,f.comp (⊤ : Subalgebra k A).val,hf⟩

theorem onto (hg : Algebra.adjoin k S = ⊤) :
    Function.Surjective (aeval (R := k) (fun i : S => i.val)) := by
  rwa [← AlgHom.range_eq_top, ← Algebra.adjoin_eq_range]

/-- Factor evaluation at the assigned values through evaluation at the generators. -/
def extend (hg : Algebra.adjoin k S = ⊤) (h : Compatible k y) : A →ₐ[k] B :=
  (aeval (R := k) (fun i : S => i.val)).liftOfSurjective (onto hg) (aeval y)
    (fun p hp => h.all p hp)

theorem extend_eval (hg : Algebra.adjoin k S = ⊤) (h : Compatible k y)
    (p : MvPolynomial S k) :
    extend hg h (aeval (fun i : S => i.val) p) = aeval y p :=
  AlgHom.liftOfSurjective_apply _ _ _ _ _

@[simp] theorem on_generator (hg : Algebra.adjoin k S = ⊤) (h : Compatible k y)
    (i : S) : extend hg h i.val = y i := by
  have he := extend_eval hg h (X i)
  rw [aeval_X, aeval_X] at he
  exact he

theorem ext (hg : Algebra.adjoin k S = ⊤) {f g : A →ₐ[k] B}
    (he : ∀ i : S, f i.val = g i.val) : f = g :=
  AlgHom.ext_of_adjoin_eq_top hg (fun x hx => he ⟨x,hx⟩)

theorem existsUnique (hg : Algebra.adjoin k S = ⊤) (h : Compatible k y) :
    ∃! F : A →ₐ[k] B, ∀ i : S, F i.val = y i :=
  ⟨extend hg h, on_generator hg h,
    fun _ hf => ext hg (fun i => (hf i).trans (on_generator hg h i).symm)⟩

theorem compatible_iff (hg : Algebra.adjoin k S = ⊤) :
    Compatible k y ↔ ∃! F : A →ₐ[k] B, ∀ i : S, F i.val = y i := by
  refine ⟨existsUnique hg, ?_⟩
  rintro ⟨f,hf,_⟩
  exact of_maps (fun _ => ⟨f,fun i => hf i.val⟩)

end PeriodFactor.RelationMap

#check PeriodFactor.RelationMap.of_witnesses
#check PeriodFactor.RelationMap.existsUnique
#print axioms PeriodFactor.RelationMap.of_witnesses
#print axioms PeriodFactor.RelationMap.compatible_iff
