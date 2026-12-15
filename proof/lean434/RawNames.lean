import RawGenerators
import RawSelection

/-! # Selecting the three specified numbers in their own weights

A single prescribed representative in a weight extends to a basis in
the quotient exactly when its class is nonzero. The three requested
representatives occur in distinct weights, so their extension tests
can be performed separately.
-/
noncomputable section
namespace PeriodFactor.Numbers

theorem raw_logTwo : (logTwo:ℂ) ∈ raw false 0 := by
  refine Or.inl ⟨rfl,?_⟩
  rw [coe_logTwo,Complex.exp_log (by norm_num : (2:ℂ) ≠ 0)]
  simpa using (isAlgebraic_rat ℚ (A := ℂ) 2)

theorem raw_zetaThree : (zetaThree:ℂ) ∈ raw false 2 := by
  exact Or.inr (Or.inl ⟨0, ![3],by decide,by decide,by decide,zetaThree_eq_mzv⟩)

theorem raw_zeta35 : (zeta35:ℂ) ∈ raw false 7 := by
  exact Or.inr (Or.inl ⟨1, ![3,5],by decide,by decide,by decide,zeta35_eq_mzv⟩)

theorem Selection.with_seeds {S : Set ℂ} {r : ℕ → Set ℂ} (b : ℕ → Set ℂ)
    (sub : ∀ n, b n ⊆ r n)
    (ind : ∀ n, LinearIndepOn k (weightProjection S r n) (b n)) :
    ∃ D : Selection S r, ∀ n, b n ⊆ D.B n := by
  choose B hB using fun n => exists_linearIndepOn_extension (ind n) (sub n)
  exact ⟨⟨B,fun n => (hB n).1,fun n => (hB n).2.2.2,fun n => (hB n).2.2.1⟩,
    fun n => (hB n).2.1⟩

private theorem prescribed {s : ℕ} {v : ℂ}
    (h : v ∉ lowerWeights {(tau:ℂ)} (raw false) s) :
    LinearIndepOn k (weightProjection {(tau:ℂ)} (raw false) s) {v} :=
  .singleton fun e => h ((Submodule.Quotient.mk_eq_zero _).mp e)

variable (h0 : (logTwo:ℂ) ∉ lowerWeights {(tau:ℂ)} (raw false) 0)
    (h2 : (zetaThree:ℂ) ∉ lowerWeights {(tau:ℂ)} (raw false) 2)
    (h7 : (zeta35:ℂ) ∉ lowerWeights {(tau:ℂ)} (raw false) 7)

include h0 h2 h7 in
theorem raw_names :
    ∃ D : Selection {(tau:ℂ)} (raw false),
      (logTwo:ℂ) ∈ D.B 0 ∧ (zetaThree:ℂ) ∈ D.B 2 ∧ (zeta35:ℂ) ∈ D.B 7 := by
  let b : ℕ → Set ℂ := fun s =>
    if s = 0 then {(logTwo:ℂ)} else if s = 2 then {(zetaThree:ℂ)}
    else if s = 7 then {(zeta35:ℂ)} else ∅
  have sub (s) : b s ⊆ raw false s := by
    unfold b
    split_ifs with a b c
    · subst s; exact Set.singleton_subset_iff.mpr raw_logTwo
    · subst s; exact Set.singleton_subset_iff.mpr raw_zetaThree
    · subst s; exact Set.singleton_subset_iff.mpr raw_zeta35
    · exact Set.empty_subset _
  have ind (s) : LinearIndepOn k (weightProjection {(tau:ℂ)} (raw false) s) (b s) := by
    unfold b
    split_ifs with a b c
    · subst s; exact prescribed h0
    · subst s; exact prescribed h2
    · subst s; exact prescribed h7
    · exact linearIndepOn_empty _ _
  obtain ⟨D,hD⟩ := Selection.with_seeds b sub ind
  exact ⟨D,hD 0 (by simp [b]),hD 2 (by simp [b]),hD 7 (by simp [b])⟩

theorem raw_names_iff :
    (∃ D : Selection {(tau:ℂ)} (raw false),
      (logTwo:ℂ) ∈ D.B 0 ∧ (zetaThree:ℂ) ∈ D.B 2 ∧ (zeta35:ℂ) ∈ D.B 7) ↔
      (logTwo:ℂ) ∉ lowerWeights {(tau:ℂ)} (raw false) 0 ∧
      (zetaThree:ℂ) ∉ lowerWeights {(tau:ℂ)} (raw false) 2 ∧
      (zeta35:ℂ) ∉ lowerWeights {(tau:ℂ)} (raw false) 7 := by
  constructor
  · rintro ⟨D,h,i,j⟩
    exact ⟨D.outside h,D.outside i,D.outside j⟩
  · rintro ⟨h,i,j⟩
    exact raw_names h i j

include h0 h2 h7 in
theorem raw_named_picks :
    ∃ D : Selection {(tau:ℂ)} (raw false), Named (D.picks (raw_le false)) := by
  obtain ⟨D,h,i,j⟩ := raw_names h0 h2 h7
  exact ⟨D,⟨⟨2,_,i⟩,rfl⟩,⟨⟨7,_,j⟩,rfl⟩,⟨⟨0,_,h⟩,rfl⟩⟩

end PeriodFactor.Numbers
#check PeriodFactor.Numbers.raw_names
#check PeriodFactor.Numbers.raw_named_picks
#print axioms PeriodFactor.Numbers.raw_names_iff
#print axioms PeriodFactor.Numbers.raw_named_picks
