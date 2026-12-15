import PeriodFactor.OrbitPair
import PeriodFactor.CMInverse

/-!
# Numerical Tate weights from complex word evaluations

The readings take values in ℂ. No endomorphism of P or polynomial over P
is required. An algebraic sample is used only on finitely many functions.
It may vary with the pair of numbers. The Galois comparison applies to
the sampled reading at parameter 2, before choosing any exponents.
-/

noncomputable section
namespace PeriodFactor.Numbers
open Galois NumberField OrbitDegree Matrix

variable {I G : Type*} [Group G]

structure OrbitRead (I G : Type*) [Group G] where
  ν : I → ℂˣ → G
  one : ∀ i, ν i 1 = 1
  φ : G → P →ₐ[k] ℂ
  start : φ 1 = P.val
  nonzero : ∀ g, φ g tau ≠ 0
  scale : ∀ g h i (t : ℂˣ), φ (g * ν i t * h) tau = (t : ℂ) * φ (g*h) tau
  poly : ∀ a, Sliced ν (fun g => φ g a)
  label : I → Γ
  dir : Γ → I
  section_dir : ∀ γ, label (dir γ) = γ

namespace OrbitRead
variable (D : OrbitRead I G)
def F (a : P) (g : G) := D.φ g a

theorem initial (a : P) : D.F a 1 = (a : ℂ) := by rw [F,D.start]; rfl

theorem initial_ne {a : P} (ha : a ≠ 0) : D.F a 1 ≠ 0 := by
  rw [D.initial]
  exact fun h => ha (Subtype.ext h)

theorem F_mul (a b : P) : D.F (a*b) = fun x => D.F a x * D.F b x :=
  funext fun _ => map_mul _ _ _

theorem tate : Eigen D.ν (D.F tau) (fun _ => 1) := by
  intro i t g _
  simpa only [F,one_mul,pow_one] using D.scale 1 g i t

theorem power {a b : P} {m : ℕ} (e : tau^m = a*b) :
    PowerPair D.ν (D.F a) (D.F b) m := by
  have h (g) : D.F a g * D.F b g = (D.φ g tau)^m := by
    rw [F,F,← map_mul,← e,map_pow]
  refine ⟨D.one,D.poly a,D.poly b,fun g => ?_,fun g l i t => ?_⟩
  · rw [h]; exact pow_ne_zero m (D.nonzero g)
  · rw [h,h,D.scale,mul_pow]

/-- One linear functional on word functions. For example, evaluation
at an algebraic torsor point divided by the value of the first reading.
The two readings and the indicated translates suffice. -/
structure Sample (a b : P) where
  L : ((words D.ν) → ℂ) →ₗ[ℂ] ℂ
  one : L (fun g => D.F a g) = 1
  alg : ∃ z : k, L (fun g => D.F b g) = (z : ℂ)
  twist : I → ℂ →+* ℂ
  finite : ∃ s : Finset k, ∀ i j, (∀ z ∈ s, D.label i z = D.label j z) →
    twist i (L (fun g => D.F a (D.ν i twoUnit * g))) =
    twist j (L (fun g => D.F a (D.ν j twoUnit * g)))

def Samples : Prop := ∀ a b : P, a ≠ 0 → Nonempty (D.Sample a b)

variable {D} {a b : P} {n : I → ℕ}

theorem Sample.dependence (S : D.Sample a b) (ea : Eigen D.ν (D.F a) n) :
    ∃ s : Finset k, ∀ i j, (∀ z ∈ s, D.label i z = D.label j z) → n i = n j := by
  obtain ⟨s,hs⟩ := S.finite
  have e (i) : S.twist i (S.L (fun g => D.F a (D.ν i twoUnit * g))) = (2:ℂ) ^ n i := by
    have ex : (fun g : words D.ν => D.F a (D.ν i twoUnit * g)) =
        ((2:ℂ)^n i) • (fun g : words D.ν => D.F a g) :=
      funext fun g => ea i twoUnit g g.prop
    rw [ex,map_smul,S.one,smul_eq_mul,mul_one,map_pow,map_ofNat]
  refine ⟨s,fun i j h => ?_⟩
  have he := hs i j h
  rw [e,e] at he
  apply Nat.pow_right_injective (a := 2) (by decide)
  apply Nat.cast_injective (R := ℂ)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using he

theorem Sample.proportional (S : D.Sample b a) (ha : a ≠ 0)
    (ea : Eigen D.ν (D.F a) n) (eb : Eigen D.ν (D.F b) n) :
    ∃ u : kˣ, a = algebraMap k P ↑u * b := by
  obtain ⟨z,hz⟩ := S.alg
  have ex : D.F b 1 • (fun g : words D.ν => D.F a g) =
      D.F a 1 • (fun g : words D.ν => D.F b g) := by
    funext g
    simpa only [Pi.smul_apply,smul_eq_mul,mul_comm] using ea.proportional eb g.prop
  have h := congrArg S.L ex
  rw [map_smul,map_smul,hz,S.one,smul_eq_mul,smul_eq_mul,mul_one,D.initial,D.initial,mul_comm] at h
  have he : a = algebraMap k P z * b := Subtype.ext h.symm
  have hn : z ≠ 0 := fun h0 => ha (by rw [he,h0,map_zero,zero_mul])
  exact ⟨Units.mk0 z hn,he⟩

theorem Samples.descend (h : D.Samples) (ha : a ≠ 0) (ea : Eigen D.ν (D.F a) n) :
    FiniteInputs (n ∘ D.dir) ∧ n = (n ∘ D.dir) ∘ D.label := by
  obtain ⟨S⟩ := h a a ha
  obtain ⟨s,hs⟩ := S.dependence ea
  exact ⟨⟨s,fun γ δ e => hs _ _ (by simpa only [D.section_dir] using e)⟩,
    funext fun i => hs _ _ (by rw [D.section_dir]; intros; rfl)⟩

/-- An effective matrix with a common algebraic eigenvector for the
right action. Both the matrix and its size may depend on the CM type. -/
structure Column (D : OrbitRead I G) (n : I → ℕ) where
  ix : Type
  [fin : Fintype ix]
  [dec : DecidableEq ix]
  B : Matrix ix ix P
  unit : IsUnit (B.map P.val)
  R : I → ℂˣ → Matrix ix ix ℂ
  action : ∀ i t g, g ∈ words D.ν →
    B.map (D.φ (D.ν i t * g)) = B.map (D.φ g) * R i t
  v : ix → k
  nz : v ≠ 0
  eig : ∀ i (t : ℂˣ),
    R i t *ᵥ (algebraMap k ℂ ∘ v) = ((t : ℂ)^n i) • (algebraMap k ℂ ∘ v)

attribute [instance] Column.fin Column.dec

theorem Column.witness (C : D.Column n) :
    ∃ a : P, a ≠ 0 ∧ Eigen D.ν (D.F a) n := by
  let x := C.B *ᵥ (algebraMap k P ∘ C.v)
  have h (g : G) : (D.φ g) ∘ x = (C.B.map (D.φ g)) *ᵥ (algebraMap k ℂ ∘ C.v) := by
    have hv : (D.φ g).toRingHom ∘ (algebraMap k P ∘ C.v) = algebraMap k ℂ ∘ C.v :=
      funext fun j => (D.φ g).commutes (C.v j)
    show (D.φ g).toRingHom ∘ (C.B *ᵥ (algebraMap k P ∘ C.v)) = _
    funext j
    rw [Function.comp_apply,RingHom.map_mulVec,hv]
    rfl
  have hx : ∃ j, x j ≠ 0 := by
    by_contra! h0
    have e : (C.B.map P.val) *ᵥ (algebraMap k ℂ ∘ C.v) = (C.B.map P.val) *ᵥ 0 := by
      rw [← D.start,← h,mulVec_zero]
      funext j
      rw [Function.comp_apply,h0,map_zero]
      rfl
    have hz := mulVec_injective_of_isUnit C.unit e
    apply C.nz
    funext j
    apply (algebraMap k ℂ).injective
    rw [Pi.zero_apply,map_zero]
    exact congrFun hz j
  obtain ⟨j,hj⟩ := hx
  refine ⟨x j,hj,fun i t g hg => ?_⟩
  have e := h (D.ν i t * g)
  rw [C.action i t g hg,← mulVec_mulVec,C.eig,mulVec_smul,← h] at e
  exact congrFun e j

def InverseColumns (D : OrbitRead I G) : Prop :=
  ∀ E : IntermediateField ℚ k, ∀ [NumberField E] [IsCMField E] [IsGalois ℚ E],
    ∀ m : GalE E → ℕ, CM.Weight (flip E) 1 m →
      Nonempty (D.Column (fun i => m ((restriction E (D.label i))⁻¹)))

def TypeWitnesses (D : OrbitRead I G) : Prop :=
  ∀ n : Γ → ℕ, ok n → CM.Weight c 1 n →
    ∃ a : P, a ≠ 0 ∧ Eigen D.ν (D.F a) (n ∘ D.label)

theorem InverseColumns.witnesses (h : D.InverseColumns) : D.TypeWitnesses := by
  intro n hn hw
  obtain ⟨K,hK,hm,m,hmw,rfl⟩ := (ok_weight_iff_CM _ _).mp ⟨hn,hw⟩
  obtain ⟨E,_,hE,hcmE,hG,l,hl,he⟩ := inverse_lift K m hmw
  obtain ⟨C⟩ := h E l hl
  obtain ⟨a,ha,ea⟩ := C.witness
  refine ⟨a,ha,?_⟩
  simpa only [Function.comp_def,he] using ea

def Paired (D : OrbitRead I G) : Prop :=
  ∀ a : P, a ≠ 0 → ∀ n, Eigen D.ν (D.F a) n → AllPairs (n ∘ D.dir)

/-- One sufficient criterion on the representation carrying each reading.
Only instances where the paired operators have common scalar layers are
covered by this particular criterion. -/
theorem paired_of_layers (hi : ∀ i t, D.ν i t⁻¹ = (D.ν i t)⁻¹)
    (h : ∀ a : P, a ≠ 0 → ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : G →* Module.End ℂ V), Nonempty (Readout D.ν ρ (D.F a)) ∧
      ∀ g : AutK, ∃ W : ScalarLayers V, ∀ l : AutK,
        W.Acts ρ (pair D.ν (D.dir (embed (g*l))) (D.dir (embed (g*conjK*l))))) :
    D.Paired := by
  intro a ha n ea
  obtain ⟨V,_,_,ρ,⟨R⟩,hw⟩ := h a ha
  exact ea.allPairs R (D.initial_ne ha) hi D.dir hw

variable (D)

open scoped Classical in
def profile (a : P) : I → ℕ :=
  if h : ∃ n, Eigen D.ν (D.F a) n then h.choose else fun _ => 0

def weight (a : P) := D.profile a ∘ D.dir

theorem profile_of_eigen (ha : a ≠ 0) (ea : Eigen D.ν (D.F a) n) :
    D.profile a = n := by
  have h : ∃ n, Eigen D.ν (D.F a) n := ⟨n,ea⟩
  rw [profile,dif_pos h]
  exact h.choose_spec.unique ea (D.initial_ne ha)

theorem eigen (ha : TateDiv a) : Eigen D.ν (D.F a) (D.profile a) := by
  obtain ⟨m,b,e⟩ := ha
  obtain ⟨n,_,hn⟩ := (D.power e).eigen
  have h : ∃ n, Eigen D.ν (D.F a) n := ⟨n,hn⟩
  rw [profile,dif_pos h]
  exact h.choose_spec

theorem divisor_type (S : D.Samples) (C : D.TypeWitnesses)
    {u : Γ → ℕ} (ho : ok u) (hw : CM.Weight c 1 u) :
    ∃ a : P, a ∣ tau ∧ D.weight a = u := by
  obtain ⟨a,ha,ea⟩ := C u ho hw
  have hcomp : CM.Weight c 1 (fun γ => 1 - u γ) := by
    intro γ
    have := hw γ
    dsimp only
    omega
  obtain ⟨b,hb,eb⟩ := C _ (sub_ok (const_ok 1) ho) hcomp
  have e : Eigen D.ν (D.F (a*b)) (fun _ => 1) := by
    rw [D.F_mul]
    have h := ea.mul eb
    have eq : (fun i => u (D.label i) + (1 - u (D.label i))) = (fun _ => 1) := by
      funext i
      have := hw (D.label i)
      omega
    rw [← eq]
    exact h
  obtain ⟨T⟩ := S (a*b) tau (mul_ne_zero ha hb)
  obtain ⟨z,hz⟩ := T.proportional tau_ne_zero D.tate e
  refine ⟨a,⟨algebraMap k P ↑z * b,hz.trans (mul_left_comm _ _ _)⟩,?_⟩
  funext γ
  rw [weight,D.profile_of_eigen ha ea,Function.comp_apply,Function.comp_apply,D.section_dir]

/-- The Galois and CM constructions use numerical complex readings only. -/
def weights (S : D.Samples) (H : D.Paired) (C : D.TypeWitnesses) : TateWeights where
  w := D.weight
  tate := by rw [weight,D.profile_of_eigen tau_ne_zero D.tate]; rfl
  mul := by
    intro a b ha hb
    have e := (D.eigen ha).mul (D.eigen hb)
    rw [← D.F_mul] at e
    rw [weight,D.profile_of_eigen (HodgeData.nonzero (ha.mul hb)) e]
    rfl
  regular := by
    intro a ha
    have hn := HodgeData.nonzero ha
    exact (ok_weight_iff_allPairs _).mpr
      ⟨(S.descend hn (D.eigen ha)).1,H a hn _ (D.eigen ha)⟩
  scalar := by
    intro a b ha hb h
    have hna := HodgeData.nonzero ha
    have hnb := HodgeData.nonzero hb
    obtain ⟨T⟩ := S b a hnb
    have e : D.profile a = D.profile b :=
      (S.descend hna (D.eigen ha)).2.trans
        ((congrArg (fun w => w ∘ D.label) h).trans (S.descend hnb (D.eigen hb)).2.symm)
    exact T.proportional hna (e ▸ D.eigen ha) (D.eigen hb)
  types := fun _ => D.divisor_type S C

theorem target (S : D.Samples) (H : D.Paired) (C : D.InverseColumns)
    (h : FiniteMotion.WeightedCover P tau) (q : MixedCoordinates) : Target :=
  target_of_weights (D.weights S H C.witnesses) h q

end OrbitRead
end PeriodFactor.Numbers
