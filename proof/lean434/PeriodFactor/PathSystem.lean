import PeriodFactor.Paths

/-!
# Divisor classification without any simultaneous decomposition

Factorisation of a monomial is tested separately along each path. This
bypasses the invariant subspace, its dimension and all commutation issues.
-/
noncomputable section
namespace PeriodFactor.CM.Paths
open Polynomial
variable {A D k I X : Type*} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    [Field k] [Algebra k A] {τ : A} (F : Paths k D I X τ)
    {a b : A} {w i j m : ℕ} {n f : X → ℕ}

omit [IsDomain A] in
/-- Units have degree zero in every positive grading. -/
theorem unit_constant (x : X) (hu : IsUnit a) : F.T x a = C (F.ι a) := by
  have h := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit (hu.map (F.T x)))
  have h1 := F.at_one x a
  rw [h,eval_C] at h1
  exact h.trans (congrArg C h1)

theorem scale_assoc (hn : F.ok n) (hw : Weight F.c w n)
    (ha : Associated a (F.μ n)) (x : X) :
    F.T x a = monomial (n x) (F.ι a) := by
  obtain ⟨u,hu⟩ := ha.symm
  rw [← hu,map_mul,show F.T x (F.μ n) = _ from (F.ray_μ hn hw).2.2 x,F.unit_constant x u.isUnit,monomial_mul_C,map_mul F.ι]

theorem injective (hn : F.ok n) (hw : Weight F.c i n)
    (hf : F.ok f) (hv : Weight F.c j f) (ha : Associated (F.μ n) (F.μ f)) :
    n = f := by
  funext x
  have eq := F.scale_assoc hf hv ha x
  rw [show F.T x (F.μ n) = _ from (F.ray_μ hn hw).2.2 x] at eq
  have hz := (map_ne_zero_iff F.ι F.embedding).mpr ((F.ray_μ hn hw).1)
  have h := congrArg natDegree eq
  rw [natDegree_monomial_eq _ hz, natDegree_monomial_eq _ hz] at h
  exact h

/-- Concentration at one degree follows independently for each curve. -/
theorem divisor_ray (hd : a ∣ τ^m) :
    F.Ray (fun x => (F.T x a).natDegree) a := by
  obtain ⟨b,hb⟩ := hd
  have hz : a*b ≠ 0 := hb ▸ pow_ne_zero m F.nz_tau
  refine ⟨left_ne_zero_of_mul hz, ?_, ?_⟩
  · intro i
    have hf : F.U i (a*b) = C (a*b) := by
      rw [← hb,map_pow,F.fix_tate,map_pow]
    exact (PeriodFactor.Factors.orbit_constant (F.U i) (F.at_zero i) hz hf).1
  · intro x
    have h : F.T x a * F.T x b = monomial m (F.ι τ ^ m) := by
      rw [← map_mul,← hb,map_pow,show F.T x τ = _ from F.scale_tau x,monomial_pow,one_mul]
    have hz' := (map_ne_zero_iff F.ι F.embedding).mpr F.nz_tau
    unfold EigenAt
    rw [← F.at_one x a]
    exact Torus.factor_monomial (pow_ne_zero m hz') h

variable [CharZero D] [Nonempty X]

theorem scalar_label (hd : a ∣ τ^m) :
    ∃ (w : ℕ) (n : X → ℕ) (u : kˣ), F.ok n ∧ Weight F.c w n ∧
      a = algebraMap k A ↑u * F.μ n := by
  have hr := F.divisor_ray hd
  obtain ⟨w, hw⟩ := F.balance hr
  have ho := F.finite_degrees hr.2.1 (fun x => ⟨_,hr.2.2 x⟩)
  obtain ⟨u,hu⟩ := F.proportional hr (F.ray_μ ho hw)
  exact ⟨w,_,u,ho,hw,hu⟩

def system : System τ X where
  c := F.c
  invol := F.invol
  e := F.e
  orient := F.orient
  ok := F.ok
  const_ok := F.const_ok
  add_ok := F.add_ok
  sub_ok := F.sub_ok
  layer_ok := F.layer_ok
  μ := F.μ
  zero := Associated.of_eq F.zero_label
  tate := F.tate
  mul := F.multiply
  inj := F.injective
  cover := by
    intro a m hd
    obtain ⟨w,n,u,hn,hw,he⟩ := F.scalar_label hd
    refine ⟨w,n,hn,hw,?_⟩
    rw [he]
    exact associated_unit_mul_left _ _ (u.isUnit.map (algebraMap k A))

include F in
theorem units_iff {x : A} : IsUnit x ↔ ∃ u : kˣ, x = algebraMap k A ↑u := by
  constructor
  · intro hu
    obtain ⟨w,n,u,hn,hw,he⟩ := F.scalar_label (show x ∣ τ^0 from hu.dvd)
    have h : Associated (F.μ n) 1 := by
      rw [he] at hu
      exact associated_one_iff_isUnit.mpr (isUnit_of_mul_isUnit_right hu)
    rw [← F.zero_label] at h
    have h0 := F.injective hn hw (F.const_ok 0) (j := 0) (fun _ => rfl) h
    exact ⟨u,by rw [he,h0,F.zero_label,mul_one]⟩
  · rintro ⟨u,rfl⟩
    exact u.isUnit.map (algebraMap k A)

/-- Exact bounded classification with units explicitly in the ground field. -/
theorem classify {x : A} :
    x ∣ τ^m ↔ ∃ (w : ℕ) (n : X → ℕ) (u : kˣ), F.ok n ∧ Weight F.c w n ∧
      (∀ t, n t ≤ m) ∧ x = algebraMap k A ↑u * F.μ n := by
  constructor
  · intro hd
    obtain ⟨w,n,hn,hw,hle,ha⟩ := F.system.dvd_iff.mp hd
    obtain ⟨v,hv⟩ := ha.symm
    obtain ⟨u,hu⟩ := F.units_iff.mp v.isUnit
    refine ⟨w,n,u,hn,hw,hle,?_⟩
    change F.μ n * ↑v = x at hv
    rw [← hv,hu,mul_comm]
  · rintro ⟨w,n,u,hn,hw,hle,he⟩
    refine F.system.dvd_iff.mpr ⟨w,n,hn,hw,hle,?_⟩
    rw [he]
    exact associated_unit_mul_left _ _ (u.isUnit.map (algebraMap k A))

end PeriodFactor.CM.Paths
