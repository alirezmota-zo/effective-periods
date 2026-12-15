import PeriodFactor.PieceOrbit
import PeriodFactor.CentralUnit
import PeriodFactor.KOrbit

/-! # From the right polynomial locus to a shift of the numerical corner -/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion Matrix MvPolynomial
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {A : (Matrix ι ι ℂ)ˣ} {G : Subgroup (Matrix ι ι ℂ)ˣ}

theorem KGeneric.change (h : KGeneric A G) (σ : ℂ ≃ₐ[k] ℂ) :
    ∃ g : G, taut G g * (A⁻¹).val = (A⁻¹).val.map σ := by
  let Q := ((A⁻¹).isUnit.map σ.toRingHom.mapMatrix).unit
  have hd : Q*A ∈ G := by
    apply (h.inverse Q).mp
    intro p hp
    change aeval (σ ∘ flat (A⁻¹).val) p = 0
    have e := congrArg σ.toAlgHom hp
    rw [comp_aeval_apply,map_zero] at e
    exact e
  refine ⟨⟨Q*A,hd⟩,?_⟩
  change ((Q*A)*A⁻¹).val = _
  rw [mul_inv_cancel_right]
  rfl

theorem Piece.shift_of_lower (F : Piece (A⁻¹).val G blockEight) (h : KGeneric A G)
    (h3 : Transcendental (Algebra.adjoin k {(tau : ℂ)}) (zetaThree : ℂ))
    (h5 : Transcendental (Algebra.adjoin k {(tau : ℂ), (zetaThree : ℂ)}) (zetaFive : ℂ)) :
    Shift k (flat (fromBlocks (A⁻¹).val 0 0 blockEight)) (cornerEight : ℂ) := by
  let Y := observe (compression F.L F.R) (A⁻¹).val G
  let D := F.action blockEight_unit
  have e : Y 1 = blockEight := by simp only [Y,observe,map_one,Matrix.one_mul,F.at_start]
  have hm : MovesEight Y := by
    intro σ _
    obtain ⟨g,hg⟩ := h.change σ
    refine ⟨g,?_⟩
    dsimp only [Y]
    rw [F.reading,← F.twists blockEight_unit σ g hg]
    have j := F.descend blockEight_unit g _ F.SD
    rwa [F.LD] at j
  obtain ⟨w,e0,e1,e2⟩ := unit_bracket D e hm h3 h5
  let W := fromBlocks (A⁻¹).val 0 0 blockEight
  have Hmul : (F.full blockEight_unit w : Matrix (ι ⊕ Fin 3) (ι ⊕ Fin 3) ℂ) * W =
      fromBlocks (taut G w * (A⁻¹).val) 0 0 (Y w) := by
    have E := D.action w
    rw [graphMat,F.at_start,graphMat] at E
    exact E
  have h0 : W (.inr 0) (.inr 0) ≠ 0 := pow_ne_zero 8 tau_cne
  have h1 : W (.inr 1) (.inr 1) ≠ 0 := pow_ne_zero 5 tau_cne
  change Shift k (flat W) (W (.inr 2) (.inr 0))
  apply triple_shift (F.orbit blockEight_unit h.orbit) (eight_lower _) (by simp)
    (by simp) (by simp) h0 h1 (F.full blockEight_unit w) ⟨w,rfl⟩
  · rw [Hmul]
    rintro (l|l)
    · rfl
    · exact e0 l
  · rw [Hmul]
    rintro (l|l)
    · rfl
    · exact e1 l
  · rw [Hmul]
    change Y w 2 0 ≠ blockEight 2 0
    unfold Y
    rw [e2]
    simp


/-- Finite, effective comparisons with a distinguished three-dimensional piece.
There is no chosen action of a scale or of complex conjugation on the group. -/
def PieceCover : Prop :=
  ∀ a b c : P, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (A : (Matrix ι ι ℂ)ˣ) (G : Subgroup (Matrix ι ι ℂ)ˣ),
      KGeneric A G ∧ (∀ l, flat (A⁻¹).val l ∈ P) ∧
      Nonempty (Piece (A⁻¹).val G blockEight) ∧
      ∀ z ∈ ({a,b,c} : Set P), (z : ℂ) ∈ Algebra.adjoin k (Set.range (flat (A⁻¹).val))

theorem PieceCover.windows (V : PieceCover)
    (h3 : Transcendental (Algebra.adjoin k {(tau : ℂ)}) (zetaThree : ℂ))
    (h5 : Transcendental (Algebra.adjoin k {(tau : ℂ), (zetaThree : ℂ)}) (zetaFive : ℂ)) :
    Windows k cornerEight := by
  intro a b c
  obtain ⟨ι,fin,dec,A,G,h,eff,⟨F⟩,hc⟩ := V a b c
  let W := fromBlocks (A⁻¹).val 0 0 blockEight
  have hl : Algebra.adjoin k (Set.range (flat (A⁻¹).val)) ≤
      Algebra.adjoin k (Set.range (flat W)) := by
    apply Algebra.adjoin_mono
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨(Sum.inl i,Sum.inl j),rfl⟩
  have E := eight_effective eff
  exact ⟨(ι ⊕ Fin 3) × (ι ⊕ Fin 3),inferInstance,inferInstance,liftTuple P (flat W) E,
    lift_mem E (hl (hc a (by simp))),lift_mem E (hl (hc b (by simp))),
    lift_mem E (hl (hc c (by simp))),lift_shift E (F.shift_of_lower h h3 h5)⟩

theorem PieceCover.prime (V : PieceCover)
    (h3 : Transcendental (Algebra.adjoin k {(tau : ℂ)}) (zetaThree : ℂ))
    (h5 : Transcendental (Algebra.adjoin k {(tau : ℂ), (zetaThree : ℂ)}) (zetaFive : ℂ)) :
    Prime zeta35 := by
  have hu : IsUnit (algebraMap k P (-(5:k)⁻¹)) :=
    (isUnit_iff_ne_zero.mpr (by norm_num : -(5:k)⁻¹ ≠ 0)).map (algebraMap k P)
  exact (associated_unit_mul_left zeta35 _ hu).prime (V.windows h3 h5).prime

theorem zeta35_prime_of_piece (V : PieceCover)
    (H : AlgebraicIndependent k (fun
                                    | (none : Option ℕ) => (Real.pi : ℂ)
                                    | some n => riemannZeta (2*n+3))) :
    Prime zeta35 := by
  have he : AlgebraicIndependent k (fun i : Option ℕ =>
      i.elim (Real.pi : ℂ) (fun n => riemannZeta (2*n+3))) := by
    convert H using 1
    funext i
    cases i <;> rfl
  exact V.prime (odd_lower he).1 (odd_lower he).2

end PeriodFactor.Numbers
