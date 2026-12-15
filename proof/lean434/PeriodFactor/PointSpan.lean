import PeriodFactor.Specialization
import Mathlib.Tactic.Ring

/-!
# Affine span of the scale and translation parameters

Fix one specialization where the scale is nonzero. An affine equation
on all relative parameters gives an affine equation in the coordinates
of every other admissible specialization. Density transfers the equation
to the original tuple, where affine independence detects its coefficients.
-/

namespace PeriodFactor.FiniteMotion
open MvPolynomial

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K]

def AffineFree (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K] (t y : K) : Prop :=
  ∀ a c d : k, algebraMap k K a * t + algebraMap k K c * y + algebraMap k K d = 0 →
    a = 0 ∧ c = 0 ∧ d = 0

def Good (b : ι → K) (D T : MvPolynomial ι k) (q : ι → k) : Prop :=
  Point b q ∧ aeval q D ≠ 0 ∧ aeval q T ≠ 0

variable [IsAlgClosed k] [Fintype ι]

theorem span {b : ι → K} {D T Y : MvPolynomial ι k} (hd : aeval b D ≠ 0)
    (hf : AffineFree k (aeval b T) (aeval b Y)) {Z : k → k → Prop}
    (hz : ∀ q r, Good b D T q → Good b D T r →
      Z (aeval r T / aeval q T) (aeval r Y - aeval q Y * (aeval r T / aeval q T)))
    (a c d : k) (H : ∀ u v, Z u v → a*u + c*v + d = 0) :
    a = 0 ∧ c = 0 ∧ d = 0 := by
  have ht : aeval b T ≠ 0 := by
    intro ht
    exact one_ne_zero (hf 1 0 0 (by simp [ht])).1
  have hdt : aeval b (D*T) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hd ht
  have good (r : ι → k) (hr : Point b r) (hne : aeval r (D*T) ≠ 0) :
      Good b D T r := by
    rw [map_mul] at hne
    exact ⟨hr,left_ne_zero_of_mul hne,right_ne_zero_of_mul hne⟩
  obtain ⟨q,hq,hne⟩ := exists_point (D*T) hdt
  have hq' := good q hq hne
  let A := (a - c * aeval q Y) / aeval q T
  have hp : aeval b (C A * T + C c * Y + C d) = 0 := by
    apply dense (D*T) hdt
    intro r hr hn
    have he := H _ _ (hz q r hq' (good r hr hn))
    simp only [map_add,map_mul,aeval_C,Algebra.algebraMap_self_apply]
    rw [← he]
    unfold A
    ring
  simp only [map_add,map_mul,aeval_C] at hp
  obtain ⟨hA,hc,hd'⟩ := hf A c d hp
  refine ⟨?_,hc,hd'⟩
  have hh := (div_eq_zero_iff.mp hA).resolve_right hq'.2.2
  simpa [hc] using hh

end PeriodFactor.FiniteMotion
