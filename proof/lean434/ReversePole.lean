import PeriodFactor.Endpoint

/-! # Reflection of a unit segment

The map on ordered coordinates is x ↦ (1 - xᵣₑᵥ). It preserves product volume
and the ordered simplex. Reflecting and reversing the letters introduces a
single factor of -1 per letter, so absolute integrability is unchanged.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Set MeasureTheory
set_option maxHeartbeats 1200000

namespace ReversePole
variable {d : ℕ}

def letters (w : Fin d → ℂ) (i : Fin d) := 1 - w i.rev
def reflect (x : Fin d → ℝ) (i : Fin d) := 1 - x i.rev

theorem preserves (d : ℕ) :
    MeasurePreserving (reflect (d := d)) volume volume :=
  (volume.measurePreserving_sub_left (1 : Fin d → ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) Fin.revPerm).symm

theorem embedding (d : ℕ) : MeasurableEmbedding (reflect (d := d)) :=
  (measurableEmbedding_subLeft (1 : Fin d → ℝ)).comp
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) Fin.revPerm).symm.measurableEmbedding

theorem inside {x : Fin d → ℝ} (hx : x ∈ simplex d 0 1) :
    reflect x ∈ simplex d 0 1 :=
  ⟨fun i => ⟨sub_pos.mpr (hx.1 i.rev).2,sub_lt_self _ (hx.1 i.rev).1⟩,
    fun _ _ h => sub_lt_sub_left (hx.2 (Fin.rev_lt_rev.mpr h)) 1⟩

theorem kernel (w : Fin d → ℂ) :
    segmentKernel 0 1 (letters w) =
      fun x => (-1:ℂ)^d * segmentKernel 0 1 w (reflect x) := by
  funext x
  have e (i : Fin d) : (1:ℂ) / ((x i : ℂ) - letters w i) =
      -(1 / ((reflect x i.rev : ℂ) - w i.rev)) := by
    rw [← div_neg]
    congr 1
    simp only [letters,reflect,Fin.rev_rev,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  simp only [segmentKernel,sub_zero,mul_one,zero_add,e,Finset.prod_neg,
    Finset.card_univ,Fintype.card_fin]
  exact congrArg ((-1:ℂ)^d * ·)
    (Equiv.prod_comp Fin.revPerm (fun i => 1 / ((reflect x i : ℂ) - w i)))

theorem integrable {w : Fin d → ℂ}
    (hi : IntegrableOn (segmentKernel 0 1 w) (simplex d 0 1)) :
    IntegrableOn (segmentKernel 0 1 (letters w)) (simplex d 0 1) := by
  have h := ((preserves d).integrableOn_comp_preimage (embedding d)).mpr hi
  have hs : simplex d 0 1 ⊆ reflect ⁻¹' simplex d 0 1 := fun _ hx => inside hx
  rw [kernel]
  exact Integrable.const_mul (h.mono_set hs) _

theorem no_interior {w : Fin d → ℂ}
    (hn : ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, (t : ℂ) ≠ w i) :
    ∀ i, ∀ t ∈ Ioo (0:ℝ) 1, (t : ℂ) ≠ letters w i := by
  intro i t ht he
  apply hn i.rev (1-t) ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  rw [Complex.ofReal_sub,Complex.ofReal_one,he,letters,sub_sub_cancel]

end ReversePole

theorem last_pole_ne (first : ∀ {n : ℕ} {w : Fin (n+1) → ℂ},
    (∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, (t : ℂ) ≠ w i) →
    MeasureTheory.IntegrableOn (segmentKernel 0 1 w) (simplex (n+1) 0 1) → w 0 ≠ 0)
    {n : ℕ} {w : Fin (n+1) → ℂ}
    (hn : ∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, (t : ℂ) ≠ w i)
    (hi : MeasureTheory.IntegrableOn (segmentKernel 0 1 w) (simplex (n+1) 0 1)) :
    w (Fin.last n) ≠ 1 := by
  intro h
  apply first (ReversePole.no_interior hn) (ReversePole.integrable hi)
  rw [ReversePole.letters,Fin.rev_zero,h,sub_self]

#print axioms ReversePole.integrable
#print axioms last_pole_ne
end PeriodFactor.Numbers
