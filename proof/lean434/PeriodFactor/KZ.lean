module

public import PeriodFactor.Numbers

@[expose] public section


/-!
# From rational semialgebraic integrals to KZ presentations

The declaration shapes below follow OpenAI's
`OAI/NumberTheory/Transcendence/MumfordTate/KZ/Defs.lean` (lines 26–76).
This file is local to the numerical project. It uses the same algebraic
closures and the standard Mathlib instances of the current toolchain.
The inclusion proved here concerns this local definition.
-/

noncomputable section
namespace PeriodFactor.Numbers.KZ

abbrev qbar : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

open MeasureTheory

abbrev realAlg : IntermediateField ℚ ℝ := algebraicClosure ℚ ℝ

structure Presentation (n : ℕ) where
  region : List (List (MvPolynomial (Fin n) realAlg × Bool))
  numerator : MvPolynomial (Fin n) realAlg
  denominator : MvPolynomial (Fin n) realAlg

namespace Presentation

variable {n : ℕ} (p : Presentation n)

def domain : Set (Fin n → ℝ) :=
  {x | ∃ clause ∈ p.region, ∀ (test : MvPolynomial (Fin n) realAlg × Bool),
    test ∈ clause → (0 < MvPolynomial.aeval x test.1 ↔ test.2 = true)}

def integrand (x : Fin n → ℝ) : ℝ :=
  MvPolynomial.aeval x p.numerator / MvPolynomial.aeval x p.denominator

def Valid : Prop :=
  p.denominator ≠ 0 ∧
  IntegrableOn p.integrand p.domain volume

def value : ℝ :=
  ∫ x in p.domain, p.integrand x ∂volume

end Presentation

def IsRealPeriodIn (n : ℕ) (x : ℝ) : Prop :=
  ∃ p : Presentation n, p.Valid ∧ p.value = x

def IsRealPeriod (x : ℝ) : Prop :=
  ∃ n, IsRealPeriodIn n x

def periodRing : Subalgebra qbar ℂ :=
  Algebra.adjoin qbar (Complex.ofReal '' {x | IsRealPeriod x})

open MvPolynomial
variable {n : ℕ} {s t : Set (Fin n → ℝ)}

/-- Scalar extension leaves every polynomial value unchanged. -/
theorem aeval_rational (x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℚ) :
    aeval x (MvPolynomial.map (algebraMap ℚ realAlg) p) = aeval x p := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, eval₂Hom_map_hom,
    ← IsScalarTower.algebraMap_eq ℚ realAlg ℝ]

abbrev Region (n : ℕ) := List (List (MvPolynomial (Fin n) realAlg × Bool))

def regionSet (r : Region n) : Set (Fin n → ℝ) :=
  {x | ∃ clause ∈ r, ∀ test ∈ clause, (0 < aeval x test.1 ↔ test.2 = true)}

def HasRegion (s : Set (Fin n → ℝ)) : Prop := ∃ r : Region n, regionSet r = s

theorem HasRegion.union (hs : HasRegion s) (ht : HasRegion t) : HasRegion (s ∪ t) := by
  obtain ⟨r,rfl⟩ := hs
  obtain ⟨u,rfl⟩ := ht
  refine ⟨r ++ u, ?_⟩
  ext x
  simp only [regionSet, Set.mem_setOf_eq, List.mem_append, Set.mem_union]
  constructor
  · rintro ⟨c,hc,h⟩
    exact hc.elim (fun hr => Or.inl ⟨c,hr,h⟩) (fun hu => Or.inr ⟨c,hu,h⟩)
  · rintro (⟨c,hc,h⟩ | ⟨c,hc,h⟩)
    · exact ⟨c,Or.inl hc,h⟩
    · exact ⟨c,Or.inr hc,h⟩

theorem HasRegion.inter (hs : HasRegion s) (ht : HasRegion t) : HasRegion (s ∩ t) := by
  obtain ⟨r,rfl⟩ := hs
  obtain ⟨u,rfl⟩ := ht
  refine ⟨r.flatMap (fun c => u.map (fun d => c ++ d)), ?_⟩
  ext x
  simp only [regionSet, Set.mem_setOf_eq, List.mem_flatMap, List.mem_map, Set.mem_inter_iff]
  constructor
  · rintro ⟨_,⟨c,hc,d,hd,rfl⟩,h⟩
    exact ⟨⟨c,hc,fun f hf => h f (List.mem_append.mpr (Or.inl hf))⟩,
      ⟨d,hd,fun f hf => h f (List.mem_append.mpr (Or.inr hf))⟩⟩
  · rintro ⟨⟨c,hc,h⟩,⟨d,hd,g⟩⟩
    exact ⟨c ++ d,⟨c,hc,d,hd,rfl⟩,fun f hf => (List.mem_append.mp hf).elim (h f) (g f)⟩

theorem HasRegion.lt (p q : MvPolynomial (Fin n) ℚ) :
    HasRegion {x : Fin n → ℝ | aeval x p < aeval x q} := by
  refine ⟨[[(MvPolynomial.map (algebraMap ℚ realAlg) (q - p),true)]], ?_⟩
  ext
  simp [regionSet, aeval_rational, sub_pos]

theorem HasRegion.le (p q : MvPolynomial (Fin n) ℚ) :
    HasRegion {x : Fin n → ℝ | aeval x p ≤ aeval x q} := by
  refine ⟨[[(MvPolynomial.map (algebraMap ℚ realAlg) (p - q),false)]], ?_⟩
  ext
  simp [regionSet, aeval_rational]

/-- Simultaneous compilation of a formula and its negation into disjunctive
normal form. Negating a formula only exchanges the two constructions. -/
theorem regions_of_semi (hs : Semi n s) : HasRegion s ∧ HasRegion sᶜ := by
  induction hs with
  | lt p q =>
    refine ⟨HasRegion.lt p q, ?_⟩
    simpa only [Set.compl_setOf,not_lt] using HasRegion.le q p
  | le p q =>
    refine ⟨HasRegion.le p q, ?_⟩
    simpa only [Set.compl_setOf,not_le] using HasRegion.lt q p
  | inter _ _ h₁ h₂ => exact ⟨h₁.1.inter h₂.1, by rw [Set.compl_inter]; exact h₁.2.union h₂.2⟩
  | union _ _ h₁ h₂ => exact ⟨h₁.1.union h₂.1, by rw [Set.compl_union]; exact h₁.2.inter h₂.2⟩
  | compl _ h => exact ⟨h.2,by rw [compl_compl]; exact h.1⟩

/-- Every defining integral has a presentation in the same dimension.
For the zero polynomial denominator the Lean integrand is identically
zero, so the presentation can use the constant denominator one. -/
theorem integral_isRealPeriodIn (hs : Semi n s)
    (p q : MvPolynomial (Fin n) ℚ)
    (hi : IntegrableOn (fun x ↦ aeval x p / aeval x q) s) :
    IsRealPeriodIn n (∫ x in s, aeval x p / aeval x q) := by
  obtain ⟨r,hr⟩ := (regions_of_semi hs).1
  let f := MvPolynomial.map (σ := Fin n) (algebraMap ℚ realAlg)
  by_cases hq : q = 0
  · let w : Presentation n := ⟨r,0,1⟩
    have hd : w.domain = s := hr
    have hw : w.integrand = fun _ => 0 := by ext; simp [Presentation.integrand,w]
    refine ⟨w,⟨one_ne_zero,?_⟩,?_⟩
    · rw [hd,hw]
      simp
    · rw [Presentation.value,hd,hw]
      simp [hq]
  · let w : Presentation n := ⟨r,f p,f q⟩
    have hd : w.domain = s := hr
    have hw : w.integrand = fun x => aeval x p / aeval x q := by
      funext x
      simp only [Presentation.integrand,w,f,aeval_rational]
    refine ⟨w,⟨(map_ne_zero_iff f (MvPolynomial.map_injective _
        (algebraMap ℚ realAlg).injective)).mpr hq,?_⟩,?_⟩
    · rwa [hd,hw]
    · rw [Presentation.value,hd,hw]

/-- Inclusion of the numerical algebra into the algebra defined by the
local KZ presentation, without inverting any period. -/
theorem P_le_periodRing : P ≤ periodRing := by
  apply Algebra.adjoin_le
  rintro _ ⟨n,s,p,q,hs,_,hi,rfl⟩
  apply Algebra.subset_adjoin
  exact ⟨_,⟨n,integral_isRealPeriodIn hs p q hi⟩,rfl⟩

end PeriodFactor.Numbers.KZ
