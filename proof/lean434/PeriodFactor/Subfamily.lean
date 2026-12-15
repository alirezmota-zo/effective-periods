import PeriodFactor.IntegralVariation

/-!
# Selecting coordinates in a polynomial transport

Specializing all the omitted parameters to zero commutes with either change
of coefficients. This construction works for empty and infinite selections
without a group law on the transport.
-/

namespace PeriodFactor
open MvPolynomial
noncomputable section
variable {A σ ρ : Type*} [CommRing A] {y : σ → A}

namespace Transport

variable (ι : ρ ↪ σ)

/-- Retain the parameters indexed by the embedding and set all others to zero. -/
def select : MvPolynomial σ A →+* MvPolynomial ρ A :=
  eval₂Hom C (Function.extend ι X (fun _ => 0))

theorem select_C (a : A) : select ι (C a) = C a := eval₂Hom_C _ _ _

theorem select_X (i : ρ) : select (A := A) ι (X (ι i)) = X i := by
  rw [select,eval₂Hom_X',ι.injective.extend_apply]

theorem select_omitted (i : σ) (hi : i ∉ Set.range ι) :
    select (A := A) ι (X i) = 0 := by
  rw [select,eval₂Hom_X',Function.extend_apply' _ _ _ hi]

/-- Changing coefficients and then selecting parameters gives the same result
as selecting parameters throughout and changing the coefficients afterwards. -/
theorem eval_select (f : A →+* MvPolynomial σ A) (p : MvPolynomial σ A) :
    eval₂Hom ((select ι).comp f) X (select ι p) = select ι (eval₂Hom f X p) := by
  have h : (eval₂Hom ((select ι).comp f) X).comp (select ι) =
      (select ι).comp (eval₂Hom f X) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,select_C,eval₂Hom_C]
    · intro i
      simp only [RingHom.comp_apply,eval₂Hom_X']
      by_cases hi : i ∈ Set.range ι
      · obtain ⟨j,rfl⟩ := hi
        rw [select_X,eval₂Hom_X']
      · rw [select_omitted ι i hi,map_zero]
  exact DFunLike.congr_fun h p

variable (T : Transport y)

/-- Restrict a transport to a subfamily, preserving both inverse identities. -/
def subfamily (T : Transport y) (ι : ρ ↪ σ) : Transport (y ∘ ι) where
  fwd := (select ι).comp T.fwd
  rev := (select ι).comp T.rev
  shift i := by
    rw [Function.comp_apply,RingHom.comp_apply,T.shift,map_add,select_C,select_X]
  unshift i := by
    rw [Function.comp_apply,RingHom.comp_apply,T.unshift,map_sub,select_C,select_X]
  cancel₁ a := by
    rw [RingHom.comp_apply,eval_select,T.cancel₁,select_C]
  cancel₂ a := by
    rw [RingHom.comp_apply,eval_select,T.cancel₂,select_C]

theorem subfamily_fixed {a : A} (ha : T.rev a = C a) :
    (T.subfamily ι).rev a = C a := by
  change select ι (T.rev a) = C a
  rw [ha,select_C]

theorem subfamily_omitted (i : σ) (hi : i ∉ Set.range ι) :
    (T.subfamily ι).fwd (y i) = C (y i) ∧ (T.subfamily ι).rev (y i) = C (y i) := by
  change select ι (T.fwd (y i)) = _ ∧ select ι (T.rev (y i)) = _
  rw [T.shift,T.unshift,map_add,map_sub,select_C,select_omitted ι i hi,add_zero,sub_zero]
  exact ⟨rfl,rfl⟩

end Transport

namespace Numbers
variable {σ ρ : Type} {B B' : Subalgebra k ℂ} {y : σ → P}

/-- One coordinate system suffices for every embedded subfamily with known image. -/
def Coordinates.subfamily (Q : Coordinates B σ) (ι : ρ ↪ σ)
    (image_eq : (P.val.comp (present k tau (Q.y ∘ ι))).range = B') : Coordinates B' ρ where
  y := Q.y ∘ ι
  T := Q.T.subfamily ι
  fixed c := Q.T.subfamily_fixed ι (Q.fixed c)
  fixed_tau := Q.T.subfamily_fixed ι Q.fixed_tau
  image_eq := image_eq

/-- No new variation or relation test is needed for the restricted family. -/
def IntegralVariation.subfamily (V : IntegralVariation y) (ι : ρ ↪ σ)
    (image_eq : (P.val.comp (present k tau (y ∘ ι))).range = B) : Coordinates B ρ :=
  (V.coordinates rfl).subfamily ι image_eq

end Numbers
end
end PeriodFactor
