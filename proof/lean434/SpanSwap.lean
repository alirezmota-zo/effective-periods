import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import SpanInterpolate

/-! # Conjugate Deligne pieces

Adapted from OpenAI's Groups/Hodge/{Internal,Split,Action,Generate}.lean.
The lower-triangular comparison is used algebraically, with spectral
projectors in place of a limiting argument.
-/
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
namespace PeriodFactor.Numbers.HodgeSpan
open OAI.NumberTheory.Transcendence.Groups Matrix DirectSum
variable {n : Type} [Fintype n] [DecidableEq n] {M : MHS n}

def lower (M : MHS n) (p q : ℤ) := part M.piece (fun i => i.1 < p ∧ i.2 < q)

private theorem star_piece {p q v} (hv : v ∈ M.piece (q,p)) :
    star v ∈ M.piece (p,q) ⊔ lower M p q :=
  M.conjSub_piece_le p q ((mem_conjSub _ _).mpr (by simpa))

private theorem star_lower {p q v} (hv : v ∈ lower M q p) :
    star v ∈ lower M p q := by
  refine part_induction (motive := fun x => star x ∈ lower M p q) hv ?_ ?_ ?_
  · intro i hi w hw
    have hsub : M.piece (i.2,i.1) ⊔ lower M i.2 i.1 ≤ lower M p q :=
      sup_le (le_part _ _ ⟨hi.2,hi.1⟩)
        (part_mono _ fun _ hj => ⟨hj.1.trans hi.2,hj.2.trans hi.1⟩)
    exact hsub (star_piece hw)
  · simp
  · intro a b ha hb
    rw [star_add]
    exact add_mem ha hb

private theorem mu_lower (t : ℂˣ) {p q v} (hv : v ∈ lower M p q) :
    (M.mu t).val *ᵥ v ∈ lower M p q := by
  refine part_induction (motive := fun x => (M.mu t).val *ᵥ x ∈ lower M p q) hv ?_ ?_ ?_
  · intro i hi w hw
    rw [weight M _ _ _ hw]
    exact Submodule.smul_mem _ _ (le_part _ i hi hw)
  · simp
  · intro _ _ ha hb
    rw [mulVec_add]
    exact add_mem ha hb

abbrev cc : GalC := Complex.conjAe.toRingEquiv

private theorem twist_cc_mul (g : GL n ℂ) (v : n → ℂ) :
    star (g.val *ᵥ v) = (twist cc g).val *ᵥ star v :=
  funext fun i => cc.toRingHom.map_mulVec g.val v i

theorem residual_lower (t : ℂˣ) {p q v} (hv : v ∈ M.piece (p,q)) :
    (twist cc (M.mu (twist cc t))).val *ᵥ v - (t : ℂ)^q • v ∈ lower M p q := by
  let b : ℂ := (twist cc t).val^q
  have hd : (M.mu (twist cc t)).val *ᵥ star v - b • star v ∈ lower M q p := by
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp (star_piece hv)
    rw [← he,mulVec_add,weight M _ _ _ hx,smul_add,add_sub_add_left_eq_sub]
    exact sub_mem (mu_lower _ hy) (Submodule.smul_mem _ _ hy)
  have hb : star b = (t : ℂ)^q := by
    change star (star (t : ℂ)^q) = _
    simp
  have hs := star_lower hd
  rwa [star_sub,twist_cc_mul,star_smul,hb,star_star] at hs

#print axioms residual_lower
end PeriodFactor.Numbers.HodgeSpan
