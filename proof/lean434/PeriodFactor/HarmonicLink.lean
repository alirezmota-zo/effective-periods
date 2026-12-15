import PeriodFactor.HarmonicInterface

/-! Matching the three low-weight generators in the strict-series convention
and separating the translation problem from the divisor classification. -/
noncomputable section
namespace PeriodFactor.Numbers
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

theorem named_primes_of_shifts (G : GeneratingFrame) (M : PointShifts G.y) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo := by
  obtain ⟨Q,h⟩ := M.coordinates G.large_range
  have he := G.small_range
  have hn := G.names
  rw [← h] at he hn
  let U := Q.subfamily G.sub he
  have hp : ∀ a ∈ Set.range U.y, Prime a := by
    rintro _ ⟨i,rfl⟩
    exact U.T.prime_coord i
  obtain ⟨hx,hy,hw,hl⟩ := hn
  exact ⟨hp _ hx,U.prime_zeta35 hx hy hw,hp _ hl⟩

variable {I σ ρ : Type}

def OddNames (y : σ → P) : Prop :=
  zetaThree ∈ Set.range y ∧ zetaFive ∈ Set.range y ∧ zeta332 ∈ Set.range y ∧ logTwo ∈ Set.range y

theorem target_of_odd_names (D : HodgeData I) (U : Coordinates zetaLog σ)
    (V : Coordinates iterated ρ) (n : OddNames U.y) : Target := by
  let j := D.dir Galois.inclusion
  have ht : D.H j tau = Polynomial.C tau * Polynomial.X := by
    rw [D.tate,← Polynomial.C_mul_X_pow_eq_monomial,pow_one]
  let M := Curve.LocalCurve.ofPolynomial (Ω := k) (D.H j) (D.one j) ht
  let F := D.weights
  obtain ⟨hx,hy,hw,hl⟩ := n
  have hz := U.prime_zeta35_of_odd hx hy hw
  have h := law_of_local_curve F M U
  have hp : ∀ a ∈ Set.range U.y, Prime a := by
    rintro _ ⟨i,rfl⟩
    exact h.extension.coord_prime i
  have pairs : F.system.TwoPairs := Galois.twoPairs
  refine ⟨σ,ρ,F.system,U.y,V.y,rfl,rfl,h,law_of_local_curve F M V,
    fun _ _ hd => F.system.not_prime hd pairs,?_,hp _ hx,hz,hp _ hl,
    twentyTwo_of_degree F.system.toDegree F.system.split_tate (hp _ hx)⟩
  intro a ha hunit hne
  obtain ⟨n,hn,hw,h⟩ := F.system.proper_iff.mp ⟨ha,hunit,hne⟩
  have hd : a ∣ tau^1 := by simpa using ha
  refine ⟨(F.system.irr_type_iff hd).mpr ⟨n,hn,hw,h⟩,
    F.system.not_prime hd pairs,n,⟨hn,hw,h⟩,?_⟩
  rintro m ⟨hm,hmw,hma⟩
  exact F.system.inj hm hmw hn hw (hma.symm.trans h)

namespace Strict
variable (G : GeneratingFrame)

def low : Set ℂ := G.L ∪ Set.range value

theorem low_sub : low G ⊆ zetaLog := by
  rintro x (h | ⟨i,rfl⟩)
  · exact G.R_sub (Or.inl (Or.inl h))
  · exact value_mem i

theorem low_mem : low G ⊆ P := fun _ h => zetaLog_le (low_sub G h)
theorem large_mem : low G ∪ G.T ⊆ P :=
  Set.union_subset (low_mem G) (fun _ h => iterated_le (G.T_sub h))

def whole := family (low G ∪ G.T) (large_mem G)
def incl : ↥(low G) ↪ ↥(low G ∪ G.T) := Set.embeddingOfSubset _ _ Set.subset_union_left

theorem names : OddNames (whole G ∘ incl G) := by
  change OddNames (family (low G) (low_mem G))
  simp only [OddNames, family_mem]
  exact ⟨Or.inr ⟨_,value3⟩,Or.inr ⟨_,value5⟩,Or.inr ⟨_,value332⟩,Or.inl G.two⟩

theorem target_of_strict (D : HodgeData I)
    (span : algebra = Algebra.adjoin k (Set.range full))
    (M : PointShifts (whole G)) : Target := by
  have es : (P.val.comp (present k tau (whole G ∘ incl G))).range = zetaLog :=
    (range_present_family (low G) (low_mem G)).trans (generated G span).symm
  have e : iterated = Algebra.adjoin k (insert (tau : ℂ) (low G ∪ G.T)) := by
    apply iterated_eq_adjoin_union (low_sub G) G.T_sub (generated G span)
    rintro S hS hT x ⟨d,hx⟩
    exact G.extra.generate S hS (fun n _ h => hT (Set.mem_iUnion.mpr ⟨n,h⟩)) d hx
  obtain ⟨Q,h⟩ := M.coordinates
    ((range_present_family (low G ∪ G.T) (large_mem G)).trans e.symm)
  have hn := names G
  rw [← h] at es hn
  exact target_of_odd_names D (Q.subfamily (incl G) es) Q hn

end Strict
end PeriodFactor.Numbers
