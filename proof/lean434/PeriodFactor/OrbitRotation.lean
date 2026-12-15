import PeriodFactor.OrbitPolarized

/-!
# CM columns from the complex-structure rotation formula

The comparison matrix here is the homological period matrix. Multiplying
a cohomological inverse comparison matrix on the left corresponds to
multiplying this transposed matrix on the right. Inverting the torus
parameter therefore gives an exponent 0 or 1.
-/
noncomputable section
namespace PeriodFactor.Numbers.OrbitRead
open OrbitDegree Galois FiniteMotion NumberField Matrix
variable {I G : Type*} [Group G] {D : OrbitRead I G}
variable {E : IntermediateField ℚ k} {m : Places E → ℕ}

def rotate {ι : Type} [DecidableEq ι] (J : Matrix ι ι ℂ) (t : ℂ) :=
  ((t+1)/2) • (1 : Matrix ι ι ℂ) + ((t-1)/(2*Complex.I)) • J

theorem rotate_eigen {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℂ)
    (v : ι → ℂ) (t : ℂ) (d : ℕ) (hd : d ≤ 1)
    (e : J *ᵥ v = (if d = 1 then Complex.I else -Complex.I) • v) :
    rotate J t *ᵥ v = (t ^ d) • v := by
  rw [rotate,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec,e,smul_smul,← add_smul]
  congr 1
  rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl <;>
    norm_num <;> field_simp <;> ring

structure Rotation (D : OrbitRead I G) (E : IntermediateField ℚ k) (m : Places E → ℕ) where
  ix : Type
  [fin : Fintype ix]
  [dec : DecidableEq ix]
  B : Matrix ix ix P
  unit : IsUnit (B.map P.val)
  J : Matrix ix ix ℂ
  b : ix → E
  nz : b ≠ 0
  pure : ∀ x : Places E, J *ᵥ (x ∘ b) = (if m x = 1 then Complex.I else -Complex.I) • (x ∘ b)
  σ : I → ℂ ≃+* ℂ
  lift : ∀ i (z : k), σ i (D.label i z) = algebraMap k ℂ z
  action : ∀ i (t : ℂˣ) g, g ∈ words D.ν →
    B.map (D.φ (D.ν i t * g)) =
      B.map (D.φ g) * (rotate J ((σ i).symm t)).map (σ i)

attribute [instance] Rotation.fin Rotation.dec

def Rotation.column (R : D.Rotation E m) (hm : CM.Weight placeConj 1 m) :
    D.Column (fun i => m (restrict E (D.label i))) where
  ix := R.ix
  B := R.B
  unit := R.unit
  R i t := (rotate R.J ((R.σ i).symm t)).map (R.σ i)
  action := R.action
  v := E.val ∘ R.b
  nz := by
    intro h
    apply R.nz
    funext j
    exact Subtype.ext (congrFun h j)
  eig := by
    intro i t
    let x := restrict E (D.label i)
    let v := x ∘ R.b
    let f := (R.σ i).toRingHom
    have hf : f ∘ v = algebraMap k ℂ ∘ (E.val ∘ R.b) :=
      funext fun j => R.lift i (R.b j).val
    have ht : f ((R.σ i).symm t) = t := (R.σ i).apply_symm_apply _
    have hv := rotate_eigen R.J v ((R.σ i).symm t) (m x) (by have := hm x; omega) (R.pure x)
    change (rotate R.J ((R.σ i).symm t)).map f *ᵥ _ = _
    rw [← hf]
    funext j
    rw [← RingHom.map_mulVec,hv,Pi.smul_apply,smul_eq_mul,map_mul,map_pow,ht]
    rfl

def Rotations (D : OrbitRead I G) : Prop :=
  ∀ E : IntermediateField ℚ k, NumberField E → IsCMField E →
    ∀ m : Places E → ℕ, CM.Weight placeConj 1 m → Nonempty (D.Rotation E m)

theorem Rotations.witnesses (h : D.Rotations) : D.TypeWitnesses := by
  intro n hn hw
  obtain ⟨K,hK,hm,m,hmw,rfl⟩ := (ok_weight_iff_CM _ _).mp ⟨hn,hw⟩
  obtain ⟨R⟩ := h K hK hm m hmw
  exact (R.column hmw).witness

variable [Group I]

def numericalWeights (T : D.PolarizedReadings) (S : D.DensePairs) (C : D.Rotations) :
    TateWeights :=
  D.weights S.samples (T.paired S.samples) C.witnesses

theorem target_of_rotations (T : D.PolarizedReadings) (S : D.DensePairs) (C : D.Rotations)
    (h : WeightedCover P tau) (q : MixedCoordinates) : Target :=
  target_of_weights (numericalWeights T S C) h q

end PeriodFactor.Numbers.OrbitRead
