import PeriodFactor.Cone

/-!
# From finite contractions to bounded factorization
-/
noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial
variable {k K ι : Type*} [Field k] [Field K] [Algebra k K] {b : ι → K}
  {A : Subalgebra k K}

theorem lift_factors (l : List A) (hn : l.prod ≠ 0) (hu : ∀ a ∈ l, ¬ IsUnit a)
    (hl : ∀ a ∈ l, (a : K) ∈ Algebra.adjoin k (Set.range b)) :
    ∃ ps : List (MvPolynomial ι k), ps.length = l.length ∧
      (∀ p ∈ ps, Varies b p) ∧ aeval b ps.prod = (l.prod : K) := by
  induction l with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons a l ih =>
    rw [List.prod_cons] at hn
    obtain ⟨ps,hps,hv,he⟩ := ih (right_ne_zero_of_mul hn)
      (fun t h => hu t (List.mem_cons_of_mem _ h))
      (fun t h => hl t (List.mem_cons_of_mem _ h))
    have ha := hl a (by simp)
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨p,hp⟩ := ha
    change aeval b p = (a : K) at hp
    refine ⟨p :: ps,by simp [hps],?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · intro c hc
        have e : a = algebraMap k A c := Subtype.ext (hp.symm.trans hc)
        have hne : c ≠ 0 := by
          intro hz
          apply left_ne_zero_of_mul hn
          rw [e,hz,map_zero]
        exact hu a (by simp) (e.symm ▸ (isUnit_iff_ne_zero.mpr hne).map (algebraMap k A))
      · exact hv t ht
    · rw [List.prod_cons,List.prod_cons,map_mul,he,hp]
      rfl

/-- The degree bound is fixed before choosing a finite set of possible factors. -/
def ConeCover (a : A) (d : ℕ) : Prop :=
  ∀ s : Finset A, ∃ (ι : Type) (_ : Fintype ι) (b : ι → K) (D f : MvPolynomial ι k),
    (∀ z ∈ s, (z : K) ∈ Algebra.adjoin k (Set.range b)) ∧
    aeval b f = (a : K) ∧ Cone b D f d

theorem ConeCover.bound [IsAlgClosed k] {a : A} {d : ℕ} (h : ConeCover a d) (ha : a ≠ 0) :
    FactorBound a d := by
  classical
  intro l e hu
  obtain ⟨ι,fi,b,D,f,hb,hf,H⟩ := h l.toFinset
  obtain ⟨ps,hps,hv,he⟩ := lift_factors l (by rwa [e]) hu
    (fun z hz => hb z (List.mem_toFinset.mpr hz))
  rw [← hps]
  exact H.bound ps hv (by rw [he,e,hf])

theorem ConeCover.atoms [IsAlgClosed k] {a : A} {d : ℕ} (h : ConeCover a d) (ha : a ≠ 0)
    (hu : ¬ IsUnit a) :
    ∃ l : List A, l.prod = a ∧ (∀ b ∈ l, Irreducible b) ∧ l.length ≤ d :=
  (h.bound ha).atoms hu

end PeriodFactor.FiniteMotion
