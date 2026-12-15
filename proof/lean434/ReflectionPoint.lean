import OddReflection
import DenseEuler
import PeriodFactor.MatrixOrbit

/-! # Algebraic specializations in the right group of a finite comparison

Choose a single invertible algebraic point L of the comparison orbit. A
right motion U sends L to another point of the orbit. Its equations are
the polynomials p(L X) with p a relation of the comparison. Their
coefficients are algebraic, so an invertible algebraic specialization r
of U sends L to a point that lifts to the orbit. Cancelling the lift of
L gives a lift of r in the right group.
-/
noncomputable section
namespace NumericalBridge.ReflectionPoint
open ComplexConjugate MvPolynomial
open PeriodFactor.FiniteMotion PeriodFactor.Numbers DenseEuler OddReflection
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

variable {ι I : Type*} [Fintype ι] [DecidableEq ι]

def Right (B : Matrix ι ι ℂ) (G : Subgroup (Matrix ι ι ℂ)ˣ) (U : Matrix ι ι ℂ) : Prop :=
  ∃ g ∈ G, (g : Matrix ι ι ℂ) * B = B * U

def Stable (G : Subgroup (Matrix ι ι ℂ)ˣ) : Prop :=
  ∀ g ∈ G, ∃ h ∈ G, (h : Matrix ι ι ℂ) = (g : Matrix ι ι ℂ).map conj

def HasSign (B : Matrix ι ι ℂ) (G : Subgroup (Matrix ι ι ℂ)ˣ) (D : Matrix ι ι ℂ) : Prop :=
  ∃ g ∈ G, (g : Matrix ι ι ℂ) = B * D * B⁻¹

def Lifts (B : Matrix ι ι ℂ) (G : Subgroup (Matrix ι ι ℂ)ˣ) (q : I → Matrix ι ι k) : Prop :=
  ∀ r : Matrix ι ι k, IsUnit r → Right B G (r.map (algebraMap k ℂ)) → ∃ i, q i = r

variable {B U V D : Matrix ι ι ℂ} {G : Subgroup (Matrix ι ι ℂ)ˣ}
    {r s : Matrix ι ι k} {q v : I → Matrix ι ι k}

theorem reflected (hu : IsUnit B) (hc : Stable G) (hd : HasSign B G D)
    (he : B⁻¹ * (B * D * B⁻¹).map conj * B = U) : Right B G U := by
  obtain ⟨g,hg,eg⟩ := hd
  obtain ⟨h,hh,eh⟩ := hc g hg
  refine ⟨h,hh,?_⟩
  rw [eh,eg,← he,← Matrix.mul_assoc,← Matrix.mul_assoc,
    B.mul_nonsing_inv (B.isUnit_iff_isUnit_det.mp hu),Matrix.one_mul]

theorem unit_point (O : MatrixOrbit k B G) :
    ∃ L : Matrix ι ι k, Point (flat B) (flat L) ∧ IsUnit L := by
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  have hd : aeval (flat B) (detPoly ι k) ≠ 0 := by
    rw [PeriodFactor.FiniteMotion.eval_det]
    exact (B.isUnit_iff_isUnit_det.mp O.unit).ne_zero
  obtain ⟨a,ha,da⟩ := exists_point _ hd
  rw [PeriodFactor.FiniteMotion.eval_det] at da
  exact ⟨restore a,ha,(restore a).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr da)⟩

omit [DecidableEq ι] in
private theorem transfer (L : Matrix ι ι k) (h : Point (pair U V) (pair r s))
    (p : MvPolynomial (ι × ι) k)
    (hp : aeval (flat (L.map (algebraMap k ℂ) * U)) p = 0) :
    aeval (flat (L * r)) p = 0 := by
  let z : ι × ι → MvPolynomial ((ι × ι) ⊕ (ι × ι)) k :=
    fun a => ∑ l, C (L a.1 l) * X (Sum.inl (l,a.2))
  have ev {K : Type} [Field K] [Algebra k K] (A W : Matrix ι ι K) :
      aeval (pair A W) (aeval z p) = aeval (flat (L.map (algebraMap k K) * A)) p := by
    rw [comp_aeval_apply]
    have e : (fun t => aeval (pair A W) (z t)) = flat (L.map (algebraMap k K) * A) := by
      funext a
      simp [z,pair,flat,Matrix.mul_apply]
    rw [e]
  have h0 := h (aeval z p) ((ev U V).trans hp)
  rw [ev] at h0
  simpa using h0

theorem inverse_equation (he : U * V = 1) (h : Point (pair U V) (pair r s)) :
    r * s = 1 := by
  apply Matrix.ext
  intro i j
  let p : MvPolynomial ((ι × ι) ⊕ (ι × ι)) k :=
    (∑ l, X (Sum.inl (i,l)) * X (Sum.inr (l,j))) - C ((1 : Matrix ι ι k) i j)
  have ev {K : Type} [Field K] [Algebra k K] (A W : Matrix ι ι K) :
      aeval (pair A W) p = (A*W) i j - (1 : Matrix ι ι K) i j := by
    by_cases e : i = j <;> simp [p,pair,Matrix.mul_apply,Matrix.one_apply,e]
  have hr := h p (by rw [ev,he,sub_self])
  rwa [ev,sub_eq_zero] at hr

theorem of_translation (O : MatrixOrbit k B G) {L : Matrix ι ι k}
    (hl : Point (flat B) (flat L)) (ul : IsUnit L)
    (hr : Point (flat B) (flat (L*r))) (ur : IsUnit r) :
    Right B G (r.map (algebraMap k ℂ)) := by
  obtain ⟨a,ha,ea⟩ := O.lift L hl ul
  obtain ⟨b,hb,eb⟩ := O.lift (L*r) hr (ul.mul ur)
  refine ⟨a⁻¹*b,G.mul_mem (G.inv_mem ha) hb,?_⟩
  rw [Units.val_mul,Matrix.mul_assoc,eb,Matrix.map_mul,← ea,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]

theorem specialize (O : MatrixOrbit k B G) (hu : Right B G U)
    (hr : IsUnit r) (h : Point (pair U V) (pair r s)) :
    Right B G (r.map (algebraMap k ℂ)) := by
  obtain ⟨L,hl,ul⟩ := unit_point O
  obtain ⟨a,ha,ea⟩ := O.lift L hl ul
  obtain ⟨g,hg,eg⟩ := hu
  apply of_translation O hl ul _ hr
  intro p hp
  apply transfer L h
  rw [← ea,Matrix.mul_assoc,← eg,← Matrix.mul_assoc]
  exact O.generic (a*g) (G.mul_mem ha hg) p hp

theorem covers (O : MatrixOrbit k B G) (hu : Right B G U) (he : U*V = 1)
    (hv : ∀ i, v i * q i = 1) (hl : Lifts B G q) : Covers U V q v := by
  intro r s h
  have hrs := inverse_equation he h
  have ur : IsUnit r := IsUnit.of_mul_eq_one s hrs
  obtain ⟨i,hi⟩ := hl r ur (specialize O hu ur h)
  refine ⟨i,hi,?_⟩
  rw [← hi] at hrs
  exact left_inv_eq_right_inv (hv i) hrs

section
variable {H : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ}
    {u z : I → Matrix (Fin 2) (Fin 2) k}

theorem log_right (O : MatrixOrbit k logB H) (hc : Stable H)
    (hd : HasSign logB H S₂) : Right logB H logG :=
  reflected O.unit hc hd log_conjugate

theorem log_covers (O : MatrixOrbit k logB H) (hc : Stable H)
    (hd : HasSign logB H S₂) (hv : ∀ i, z i * u i = 1) (hl : Lifts logB H u) :
    Covers logG logG u z :=
  covers O (log_right O hc hd) (involution₂ _) hv hl

end

section
variable {H : Subgroup (Matrix (Fin 3) (Fin 3) ℂ)ˣ}
    {u z : I → Matrix (Fin 3) (Fin 3) k}

theorem zeta_right (O : MatrixOrbit k zetaB H) (hc : Stable H)
    (hd : HasSign zetaB H S) : Right zetaB H zetaG :=
  reflected O.unit hc hd zeta_conjugate

theorem zeta_covers (O : MatrixOrbit k zetaB H) (hc : Stable H)
    (hd : HasSign zetaB H S) (hv : ∀ i, z i * u i = 1) (hl : Lifts zetaB H u) :
    Covers zetaG zetaG u z :=
  covers O (zeta_right O hc hd) (involution _ _ _) hv hl

end

#print axioms log_covers
#print axioms zeta_covers

end NumericalBridge.ReflectionPoint
