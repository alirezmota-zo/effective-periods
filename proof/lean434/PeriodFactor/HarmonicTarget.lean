import PeriodFactor.HarmonicPeriod
import PeriodFactor.SectionShift

/-! The target needs no input naming ζ(3,5) in Hoffman coordinates. -/
noncomputable section
namespace PeriodFactor.Numbers
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1200000

variable {σ ρ I : Type}

def HoffmanNames (y : σ → P) : Prop :=
  zetaThree ∈ Set.range y ∧ zeta32 ∈ Set.range y ∧ zeta332 ∈ Set.range y ∧ logTwo ∈ Set.range y

theorem target_of_hoffman (D : HodgeData I) (U : Coordinates zetaLog σ)
    (V : Coordinates iterated ρ) (n : HoffmanNames U.y) : Target := by
  let j := D.dir Galois.inclusion
  have ht : D.H j tau = Polynomial.C tau * Polynomial.X := by
    rw [D.tate,← Polynomial.C_mul_X_pow_eq_monomial,pow_one]
  let M := Curve.LocalCurve.ofPolynomial (Ω := k) (D.H j) (D.one j) ht
  let F := D.weights
  obtain ⟨hx,hy,hw,hl⟩ := n
  have hz := U.prime_zeta35 hx hy hw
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

theorem target_of_hoffman_section {J : Type} [Nonempty J] {A : J → Subalgebra k ℂ}
    {F : FiniteHodge A I} (C : FiniteComparison F) {y : σ → P}
    (S : SectionOrbit y) (hs : S.EntryTest)
    (e : (P.val.comp (present k tau y)).range = iterated) (f : ρ ↪ σ)
    (ef : (P.val.comp (present k tau (y ∘ f))).range = zetaLog)
    (n : HoffmanNames (y ∘ f)) : Target := by
  obtain ⟨Q,h⟩ := (S.shifts hs).coordinates e
  subst y
  exact target_of_hoffman C.data (Q.subfamily f ef) Q n

end PeriodFactor.Numbers
