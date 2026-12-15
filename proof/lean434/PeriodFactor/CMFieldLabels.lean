import PeriodFactor.GaloisDescent
import Mathlib.NumberTheory.NumberField.CMField

/-!
# Labels on genuine finite CM fields

An admissible function on algebraic embeddings factors through the
embeddings of one finite CM number field. Conversely, every function on the
embeddings of such a field pulls back to an admissible function. The
pairing condition descends and ascends along this restriction, too.
-/

noncomputable section
namespace PeriodFactor.Numbers.Galois
open NumberField ComplexConjugate Polynomial IntermediateField

theorem real_adjoin {s : Finset k} (hs : ∀ z ∈ s, realAtAllPlaces z) :
    IsTotallyReal (adjoin ℚ (s : Set k)) := by
  change IsTotallyReal (adjoin ℚ (s : Set k)).toSubfield
  apply isTotallyReal_iff_le_maximalRealSubfield.mpr
  intro x hx
  change x ∈ adjoin ℚ (s : Set k) at hx
  apply IntermediateField.adjoin_induction ℚ
    (p := fun z _ => z ∈ maximalRealSubfield k) _ _ _ _ _ hx
  · intro z hz φ
    exact hs z hz φ.toRatAlgHom
  · intro r φ
    change conj (φ (algebraMap ℚ k r)) = φ (algebraMap ℚ k r)
    simp
  · exact fun _ _ _ _ => add_mem
  · exact fun _ _ => inv_mem
  · exact fun _ _ _ _ => mul_mem

theorem imaginary_totally_complex {E : Type*} [Field E] (z : E) (hz : z^2 = -1) :
    IsTotallyComplex E := by
  refine ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.mp ?_⟩
  intro hr
  have he : conj (w.embedding z) = w.embedding z :=
    DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hr)) z
  have h : w.embedding z = Complex.I ∨ w.embedding z = -Complex.I := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,hz,map_neg,map_one,Complex.I_sq]
  have hi := neg_ne_self.mpr Complex.I_ne_zero
  rcases h with h|h
  · rw [h,Complex.conj_I] at he
    exact hi he
  · rw [h,map_neg,Complex.conj_I,neg_neg] at he
    exact hi he.symm

theorem imaginary_quadratic (F : IntermediateField ℚ k) [IsTotallyReal F] :
    Algebra.IsQuadraticExtension F F⟮i⟯ := by
  have hi : IsIntegral F i :=
    IsIntegral.tower_top (A := F) (Algebra.IsIntegral.isIntegral (R := ℚ) i)
  have h₂ : Module.finrank F F⟮i⟯ ≤ 2 := by
    have h : minpoly F i ∣ (X^2 - C (-1)) := by
      apply minpoly.dvd
      rw [map_sub,map_pow,aeval_X,aeval_C,map_neg,map_one,
        show i^2 = -1 from Subtype.ext Complex.I_sq,sub_self]
    rw [adjoin.finrank hi]
    exact (natDegree_le_of_dvd h (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).ne_zero).trans
      (natDegree_X_pow_sub_C (n := 2)).le
  have h₁ : Module.finrank F F⟮i⟯ ≠ 1 := by
    intro h
    obtain ⟨z,hz⟩ := mem_bot.mp (finrank_adjoin_simple_eq_one_iff.mp h)
    let φ := (inclusion.comp F.val).toRingHom
    have he : conj (φ z) = φ z := DFunLike.congr_fun
      (ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal φ)) z
    change conj (inclusion (algebraMap F k z)) = inclusion (algebraMap F k z) at he
    rw [hz,show inclusion i = Complex.I from rfl,Complex.conj_I] at he
    exact neg_ne_self.mpr Complex.I_ne_zero he
  have h₀ : 0 < Module.finrank F F⟮i⟯ :=
    (adjoin.finrank hi).symm ▸ minpoly.natDegree_pos hi
  haveI : Module.Free F F⟮i⟯ := Module.Free.of_divisionRing F F⟮i⟯
  exact ⟨by omega⟩

theorem imaginary_CM (F : IntermediateField ℚ k) [IsTotallyReal F] [FiniteDimensional ℚ F] :
    NumberField (F⟮i⟯.restrictScalars ℚ) ∧ IsCMField (F⟮i⟯.restrictScalars ℚ) := by
  haveI : FiniteDimensional F F⟮i⟯ := adjoin.finiteDimensional
    (IsIntegral.tower_top (A := F) (Algebra.IsIntegral.isIntegral (R := ℚ) i))
  haveI : FiniteDimensional ℚ F⟮i⟯ := FiniteDimensional.trans ℚ F F⟮i⟯
  haveI : Algebra.IsIntegral ℚ F⟮i⟯ := Algebra.IsIntegral.of_finite ℚ _
  haveI : Algebra.IsQuadraticExtension F F⟮i⟯ := imaginary_quadratic F
  haveI : IsTotallyComplex F⟮i⟯ := imaginary_totally_complex
    (⟨i,mem_adjoin_simple_self F i⟩ : F⟮i⟯)
    (Subtype.ext (show i^2 = -1 from Subtype.ext Complex.I_sq))
  exact ⟨(show NumberField F⟮i⟯ from ⟨⟩), IsCMField.ofCMExtension F F⟮i⟯⟩

/-- Every finite set of admissible tests is contained in a single finite
CM number field, constructed by adjoining i to a totally real field. -/
theorem tests_in_CM {s : Finset k} (hs : ∀ z ∈ s, Commutes z) :
    ∃ K : IntermediateField ℚ k, NumberField K ∧ IsCMField K ∧ ∀ z ∈ s, z ∈ K := by
  classical
  have h : ∀ z : s, ∃ x y : k, realAtAllPlaces x ∧ realAtAllPlaces y ∧ z.val = x + i*y :=
    fun z => (commutes_iff _).mp (hs _ z.prop)
  choose x y hxy using h
  let t := Finset.univ.image x ∪ Finset.univ.image y
  let F := adjoin ℚ (t : Set k)
  haveI : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    (fun z _ => Algebra.IsIntegral.isIntegral z)
  haveI : IsTotallyReal F := by
    apply real_adjoin
    intro z hz
    rcases Finset.mem_union.mp hz with hx | hy
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
      exact (hxy u).1
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
      exact (hxy u).2.1
  obtain ⟨hF,hcm⟩ := imaginary_CM F
  refine ⟨_,hF,hcm,fun z hz => ?_⟩
  have ht : ∀ a ∈ t, a ∈ F⟮i⟯ := by
    intro a ha
    exact F⟮i⟯.algebraMap_mem (⟨a,IntermediateField.subset_adjoin ℚ (t : Set k) ha⟩ : F)
  let u : s := ⟨z,hz⟩
  change u.val ∈ F⟮i⟯
  rw [(hxy u).2.2]
  exact add_mem (ht _ (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ u))))
    (mul_mem (mem_adjoin_simple_self F i)
      (ht _ (Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ u)))))

abbrev Places (K : IntermediateField ℚ k) := K →ₐ[ℚ] ℂ

def restrict (K : IntermediateField ℚ k) (γ : Γ) : Places K :=
  γ.comp K.val

def placeConj {K : IntermediateField ℚ k} (φ : Places K) : Places K :=
  (Complex.conjAe.toAlgHom.restrictScalars ℚ).comp φ

theorem restrict_surjective (K : IntermediateField ℚ k) :
    Function.Surjective (restrict K) :=
  IsAlgClosed.surjective_restrictDomain_of_isAlgebraic (L := K) (E := k)

theorem restrict_conj (K : IntermediateField ℚ k) (γ : Γ) :
    restrict K (c γ) = placeConj (restrict K γ) := rfl

theorem commutes_CM (K : IntermediateField ℚ k) [NumberField K] [IsCMField K]
    (z : K) : Commutes z.val := by
  let f := IsCMField.complexConj K
  have he (γ : Γ) : γ (f z).val = conj (γ z.val) :=
    (IsCMField.isConj_complexConj K (restrict K γ).toRingHom).eq z
  have hb : bar z.val = (f z).val := inclusion.injective (he inclusion).symm
  intro γ
  rw [hb,he]

theorem ok_CM (K : IntermediateField ℚ k) [NumberField K] [IsCMField K]
    (m : Places K → ℕ) : ok (fun γ => m (restrict K γ)) := by
  obtain ⟨u,hu⟩ := Field.exists_primitive_element ℚ K
  refine ⟨{u.val},?_,fun γ δ h => congrArg m ?_⟩
  · simpa using commutes_CM K u
  · exact (Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ
      (fun _ => IsAlgClosed.splits _) u (restrict K γ)).mp hu (restrict K δ) (h u.val (by simp))

theorem factors_CM {n : Γ → ℕ} (h : ok n) :
    ∃ K : IntermediateField ℚ k, NumberField K ∧ IsCMField K ∧
      ∃ m : Places K → ℕ, n = fun γ => m (restrict K γ) := by
  obtain ⟨s,hs,ht⟩ := h
  obtain ⟨K,hK,hcm,hks⟩ := tests_in_CM hs
  choose f hf using restrict_surjective K
  refine ⟨K,hK,hcm,n ∘ f,funext (fun γ => ht γ (f (restrict K γ)) ?_)⟩
  intro z hz
  exact DFunLike.congr_fun (hf (restrict K γ)).symm ⟨z,hks _ hz⟩

theorem ok_iff_CM (n : Γ → ℕ) :
    ok n ↔ ∃ K : IntermediateField ℚ k, NumberField K ∧ IsCMField K ∧
      ∃ m : Places K → ℕ, n = fun γ => m (restrict K γ) := by
  refine ⟨factors_CM,?_⟩
  rintro ⟨K,hK,hcm,m,rfl⟩
  exact ok_CM K m

/-- In weight one the descended label selects exactly one embedding in
each pair of complex conjugate embeddings of the CM field. -/
theorem ok_weight_iff_CM (n : Γ → ℕ) (w : ℕ) :
    ok n ∧ CM.Weight c w n ↔
      ∃ K : IntermediateField ℚ k, NumberField K ∧ IsCMField K ∧
        ∃ m : Places K → ℕ, CM.Weight placeConj w m ∧ n = fun γ => m (restrict K γ) := by
  constructor
  · rintro ⟨hn,hw⟩
    obtain ⟨K,hK,hcm,m,rfl⟩ := factors_CM hn
    refine ⟨K,hK,hcm,m,?_,rfl⟩
    intro φ
    obtain ⟨γ,rfl⟩ := restrict_surjective K φ
    exact hw γ
  · rintro ⟨K,hK,hcm,m,hw,rfl⟩
    exact ⟨ok_CM K m,fun γ => hw (restrict K γ)⟩

end PeriodFactor.Numbers.Galois
