import PeriodFactor.Subquotient
import PeriodFactor.AttachEight
import PeriodFactor.AffineGeneric

/-! # Lift a single selected comparison piece to the full graph orbit -/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion Matrix ComplexConjugate
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 200000
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {B : Matrix ι ι ℂ} {G : Subgroup (Matrix ι ι ℂ)ˣ} {C : Matrix κ κ ℂ}

theorem InverseGeneric.change (h : InverseGeneric B G) (hb : IsUnit B) (σ : ℂ ≃ₐ[k] ℂ) :
    ∃ g : G, taut G g * B = B.map σ := by
  obtain ⟨g,hg,e⟩ := (h (B.map σ) (hb.map σ.toRingHom.mapMatrix)).mp
    (fun _ hp => hp σ)
  exact ⟨⟨g,hg⟩,e⟩

namespace Piece
variable (F : Piece B G C)

def full (u : IsUnit C) := (F.action u).lift (taut G)

theorem full_action (u : IsUnit C) (g : G) :
    (F.full u g : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) = fromBlocks (taut G g) 0 0 (F.A g) := rfl

theorem orbit (u : IsUnit C) (O : MatrixOrbit k B G) :
    MatrixOrbit k (fromBlocks B 0 0 C) (F.full u).range := by
  have e := (F.action u).orbit O
  rw [graphMat,F.at_start] at e
  exact e

theorem twists (u : IsUnit C) (σ : ℂ ≃ₐ[k] ℂ) (g : G) (he : taut G g * B = B.map σ) :
    F.A g * C = C.map σ := by
  have unaffected {α β : Type} (U : Matrix α β k) : (overC U).map σ = overC U := by
    ext i j
    exact σ.commutes (U i j)
  have h := F.descend u g _ F.SD
  rw [F.LD] at h
  rw [← h,D,← Matrix.mul_assoc (taut G g),he]
  have t := congrArg (fun V : Matrix κ κ ℂ => V.map σ) F.value
  rw [Matrix.map_mul,Matrix.map_mul,unaffected,unaffected] at t
  exact t

theorem full_bar (u : IsUnit C) (p q : G) (h : taut G q = (taut G p).map conj) :
    (F.full u q : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) =
    (F.full u p : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ).map conj := by
  rw [F.full_action,F.full_action,fromBlocks_map,h,F.natural u p q h]
  simp

theorem direct {F : Piece B G blockEight}
    (O : MatrixOrbit k B G) (eff : ∀ l, flat B l ∈ P)
    (p q : G) (h : taut G q = (taut G p).map conj)
    (hit : overC F.L * (taut G p * F.D) = blockEight * diagonal ![(2:ℂ)^8,2^5,1]) :
    ∃ W : EightBlock, Algebra.adjoin k (Set.range (flat B)) ≤
      Algebra.adjoin k (Set.range (flat W.B)) := by
  have a : F.A p = leftEight 2 := by
    apply blockEight_unit.mul_left_inj.mp
    have e := F.descend blockEight_unit p _ F.SD
    rw [F.LD,hit] at e
    rw [leftEight_mul]
    exact e.symm
  refine eight_attach (F.orbit blockEight_unit O) eff
    ⟨_,⟨p,rfl⟩⟩ ⟨_,⟨q,rfl⟩⟩ (F.full_bar blockEight_unit p q h) (taut G p) ?_
  exact congrArg (fun M => fromBlocks (taut G p) 0 0 M) a

end Piece
end PeriodFactor.Numbers
