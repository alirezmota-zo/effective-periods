import NamedTheorem
import BoundedSource
import SegmentAll

/-! # Two simultaneous named coordinate systems with one CM law
The family of names remains independent modulo the smaller weight filtration
by composing with the natural map on quotients. Both choices of coordinates
are made using the same comparison data and the same CM system. -/
noncomputable section
namespace NumericalBridge.Simultaneous
open PeriodFactor PeriodFactor.Numbers MvPolynomial
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 340000

theorem small_log (l : Nat.Primes) : logComplex l ∈ raw false 0 := by
  refine Or.inl ⟨rfl,?_⟩
  have hl : 0 < (l.val:ℝ) := by exact_mod_cast l.property.pos
  rw [logComplex,← Complex.ofReal_exp,Real.exp_log hl,Complex.ofReal_natCast]
  simpa using (isAlgebraic_rat ℚ (A := ℂ) (l.val:ℚ))

theorem embedBoth {big : Bool} (L : LogsIndependent) {D : RawChoice big}
    (hD : ∀ n, seeds n ⊆ D.B n) :
    ∃ e : Index ↪ D.Ix, D.picks (raw_le big) ∘ e = value := by
  let f (i : Index) : D.Ix := ⟨stage i,value i,hD _ (in_seeds i)⟩
  have hi : Function.Injective f := by
    intro a b e
    have g : stage a = stage b := congrArg Sigma.fst e
    have z : (value a:ℂ) = (value b:ℂ) := congrArg (fun x : D.Ix => x.2.val) e
    rcases a with l|(_|n) <;> rcases b with m|(_|r) <;> simp only [stage] at g
    · rw [logs_injective L (show logComplex l = logComplex m from z)]
    all_goals first | rfl | omega | rw [show n = r by omega]
  exact ⟨⟨f,hi⟩,rfl⟩

theorem sub_small (s : ℕ) : seeds s ⊆ raw false s := by
  unfold seeds
  split_ifs with h e r
  · subst s
    rintro _ ⟨l,rfl⟩
    exact small_log l
  · subst s
    exact Set.singleton_subset_iff.mpr raw_zeta35
  · have eq : 2*((s-2)/2)+2=s := by omega
    have z := FiniteSource.oddRawSmall ((s-2)/2)
    rw [eq] at z
    exact Set.singleton_subset_iff.mpr z
  · exact Set.empty_subset _

theorem independent_small (s : ℕ) (h : LinearIndepOn k (proj s) (seeds s)) :
    LinearIndepOn k (weightProjection {(tau:ℂ)} (raw false) s) (seeds s) := by
  let U := lowerWeights {(tau:ℂ)} (raw false) s
  let V := earlier s
  have sub : U ≤ V := by
    apply Algebra.adjoin_mono
    exact Set.union_subset_union (Set.Subset.refl _)
      (Set.iUnion_mono (fun m => Set.iUnion_mono (fun _ => raw_sub false m)))
  let f := U.toSubmodule.mapQ V.toSubmodule (LinearMap.id : ℂ →ₗ[k] ℂ)
    (show U.toSubmodule ≤ V.toSubmodule.comap LinearMap.id from sub)
  exact LinearIndepOn.of_comp f h

def JointLaw : Prop :=
  ∃ (S : CM.System tau Galois.Γ), S.c = Galois.c ∧ S.ok = Galois.ok ∧
    ∀ big : Bool, ∃ (σ : Type) (y : σ → P) (e : Index ↪ σ),
      y ∘ e = value ∧ NumericalLaw (baseAlg big) S y

theorem both (h : HasFiniteSource) : JointLaw := by
  obtain ⟨p,H⟩ := h
  have L : LogsIndependent := H.primeLogs
  have Z (n : ℕ) : (oddValue n:ℂ) ∉ earlier (2*n+2) := by
    obtain ⟨D⟩ := H.oddFrame n
    exact OddTest.outside H.selected n D (FiniteSource.oddRaw n)
  obtain ⟨I,A,⟨N⟩⟩ := comparisons_of_finite_source ⟨p,H⟩
  obtain ⟨T,_,⟨W⟩,M,R⟩ := N.resolves
  have h8 := ((M.probes true).responds_iff
    (Submodule.subset_span (raw_sub false _ raw_zeta35))).mp R.double
  have hs := seeds_indep L Z h8
  refine ⟨W.system,rfl,rfl,?_⟩
  intro big
  have hb : ∀ s, seeds s ⊆ raw big s := by
    cases big
    · exact sub_small
    · exact seeds_sub FiniteSource.oddRaw
  have hi : ∀ s, LinearIndepOn k (weightProjection {(tau:ℂ)} (raw big) s) (seeds s) := by
    cases big
    · exact fun s => independent_small s (hs s)
    · exact hs
  obtain ⟨D,hD⟩ := Selection.with_seeds seeds hb hi
  obtain ⟨Q,hQ⟩ := (M.probes big).coordinates D
  obtain ⟨e,he⟩ := embedBoth L hD
  refine ⟨D.Ix,Q.y,e,by rw [hQ,he],?_⟩
  exact system_law W.system W.units ((T N.base).scales (M.probes big).grade) Q

end NumericalBridge.Simultaneous
namespace NumericalBridge
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 340000
open PeriodFactor.Numbers

def Paper : Prop :=
  Target ∧ Simultaneous.Statement ∧ Simultaneous.JointLaw ∧ BoundedPeriods ∧
    ∀ J : Ideal (Algebra.adjoin k (Set.range Simultaneous.value)), J.IsPrime →
      (J.map (Algebra.adjoin k (Set.range Simultaneous.value)).val.toRingHom).IsPrime

theorem paper_of_finite_source (h : HasFiniteSource) : Paper :=
  ⟨target_of_finite_source h, simultaneous_of_finite_source h, Simultaneous.both h,
    bounded_of_finite_source h, simultaneous_prime_ideals h⟩

end NumericalBridge
#check NumericalBridge.paper_of_finite_source
#print axioms NumericalBridge.Simultaneous.both
#print axioms NumericalBridge.paper_of_finite_source
