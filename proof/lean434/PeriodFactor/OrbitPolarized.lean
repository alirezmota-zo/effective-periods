import PeriodFactor.OrbitLayers
import PeriodFactor.OrbitSamples

/-!
# Descent of polarized comparison readings

If the cocharacter is conjugated by i, its value at an algebraic
trivialization is transported back by the inverse of i. Thus the numerical
label corresponds to inverse restriction. The calculation below reverses
the order of the two factors and makes no commutativity assumption.
-/

noncomputable section
namespace PeriodFactor.Numbers.OrbitRead
open OrbitDegree Galois FiniteMotion
variable {I G : Type*} [Group I] [Group G] {D : OrbitRead I G}

structure PolarizedReadings (D : OrbitRead I G) where
  res : I →* AutK
  label : ∀ i, D.label i = embed ((res i)⁻¹)
  c : I
  conj : res c = conjK
  pure : ∀ a : P, a ≠ 0 → Nonempty (LinearReading D.ν (D.F a) c)

namespace PolarizedReadings
variable (T : D.PolarizedReadings)

theorem onto : Function.Surjective T.res := by
  intro g
  let j := D.dir (embed (g⁻¹))
  have h : embed ((T.res j)⁻¹) = embed (g⁻¹) := (T.label j).symm.trans (D.section_dir _)
  have e : (T.res j)⁻¹ = g⁻¹ := by
    apply AlgEquiv.ext
    intro x
    exact inclusion.injective (DFunLike.congr_fun h x)
  exact ⟨j,inv_injective e⟩

include T in
theorem paired (S : D.Samples) : D.Paired := by
  intro a ha n ea
  obtain ⟨R⟩ := T.pure a ha
  obtain ⟨r,hr⟩ := ea.polarized_sums (D.initial_ne ha) R
  have h (i : I) : n i = (n ∘ D.dir) (embed ((T.res i)⁻¹)) := by
    rw [← T.label]
    exact congrFun (S.descend ha ea).2 i
  have hc : conjK⁻¹ = conjK := by
    apply inv_eq_iff_mul_eq_one.mpr
    apply AlgEquiv.ext
    intro x
    exact Subtype.ext (Complex.conj_conj _)
  intro g
  obtain ⟨u,hu⟩ := T.onto (g⁻¹)
  refine ⟨n (1*u) + n (1*T.c*u),fun l => ?_⟩
  obtain ⟨v,hv⟩ := T.onto (l⁻¹)
  have eq : n (v*u) + n (v*T.c*u) = n (1*u) + n (1*T.c*u) := by
    apply Nat.pow_right_injective (a := 2) (by decide)
    apply Nat.cast_injective (R := ℂ)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (hr v u).trans (hr 1 u).symm
  rw [h (v*u),h (v*T.c*u),map_mul,map_mul,map_mul,hv,hu,T.conj,
    mul_inv_rev,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,hc,← mul_assoc] at eq
  exact eq

def weights (T : D.PolarizedReadings) (S : D.DensePairs) (C : D.InverseColumns) : TateWeights :=
  D.weights S.samples (T.paired S.samples) C.witnesses

include T in
theorem target (S : D.DensePairs) (C : D.InverseColumns)
    (h : WeightedCover P tau) (q : MixedCoordinates) : Target :=
  target_of_weights (T.weights S C) h q

end PolarizedReadings
end PeriodFactor.Numbers.OrbitRead
