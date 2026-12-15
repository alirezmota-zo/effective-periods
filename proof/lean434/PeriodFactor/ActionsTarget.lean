import PeriodFactor.HarmonicLink
import PeriodFactor.MixedEntries
import PeriodFactor.OrbitTables

/-! # Combining the matrix constructions at the unchanged numerical target -/
noncomputable section
namespace PeriodFactor.Numbers
open Moving Window
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1800000
variable {Λ : Type} [LinearOrder Λ] [WellFoundedLT Λ]
variable {A : Window.Cover} {V : Type} [AddCommGroup V] [Module k V]

theorem named_primes_of_entries (G : GeneratingFrame) (U : Window.Layers A G.y Λ) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo :=
  U.shifts.elim (named_primes_of_shifts G)

theorem named_primes_of_detection (G : GeneratingFrame) (H : Test k V G.y tau) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo :=
  H.pencil.elim (fun p => named_primes_of_shifts G p.pointShifts)

theorem target_of_detection {I : Type} (D : HodgeData I) (G : GeneratingFrame)
    (H : Test k V G.y tau) : Target :=
  H.pencil.elim (fun p => target_of_frame D G p.pointShifts)

variable {Ω : Type*} [CommRing Ω] [IsDomain Ω] [Algebra k Ω]

theorem target_of_chart {σ ρ : Type} (F : TateWeights) (M : Curve.LocalCurve k Ω tau)
    (U : Coordinates zetaLog σ) (V : Coordinates iterated ρ) (n : HoffmanNames U.y) :
    Target := by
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

theorem target_of_entries (F : TateWeights) (M : Curve.LocalCurve k Ω tau)
    (G : GeneratingFrame) (U : Window.Layers A G.y Λ) : Target := by
  obtain ⟨s⟩ := U.shifts
  obtain ⟨Q,h⟩ := s.coordinates G.large_range
  have he := G.small_range
  have hn := G.names
  rw [← h] at he hn
  exact target_of_chart F M (Q.subfamily G.sub he) Q hn

variable {I H : Type*} [Group I] [Group H]

theorem target_of_matrix_data (T : OrbitTables I H) (L : T.MatrixAction)
    (D : T.Density) (R : T.orbit.PolarizedReadings) (C : T.orbit.Rotations)
    (M : Curve.LocalCurve k Ω tau) (G : GeneratingFrame) (U : Window.Layers A G.y Λ) :
    Target :=
  target_of_entries (T.weights L D R C) M G U

end PeriodFactor.Numbers
