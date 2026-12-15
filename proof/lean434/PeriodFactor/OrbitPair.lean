import PeriodFactor.OrbitDegree
import PeriodFactor.ExpOrbit
import PeriodFactor.GaloisDescent

/-!
# Equality of paired exponents from a common filtration

The representation need not be semisimple. If A and B act by the same nonzero
scalars on the successive quotients of an exhaustive filtration, B⁻¹A acts
unipotently on each filtration piece. A polynomial in matrix coefficients
and inverse matrix coefficients is therefore polynomial along its powers.
An eigenfunction on words with nonzero value at the identity must have the
same multiplier on A and B, by comparing leading coefficients under translation.
-/

noncomputable section
namespace PeriodFactor.OrbitDegree
open Polynomial
variable {G V I : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

theorem shift_multiplier {a b : ℂ} {p : ℂ[X]} (hp : p ≠ 0)
    (h : ∀ j : ℕ, a * p.eval ((j : ℂ) + 1) = b * p.eval (j : ℂ)) : a = b := by
  have e : C a * p.comp (X + C 1) = C b * p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨j, rfl⟩
    change (C a * p.comp (X + C 1)).eval _ = (C b * p).eval _
    rw [eval_mul, eval_mul, eval_C, eval_C, eval_comp, eval_add, eval_X, eval_C]
    exact h j
  have t := congrArg Polynomial.leadingCoeff e
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C,
    leadingCoeff_comp (by rw [natDegree_X_add_C]; decide), (monic_X_add_C _).leadingCoeff,
    one_pow, mul_one] at t
  exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hp) t

/-- Scalar action modulo each preceding step, for a fixed exhaustive filtration. -/
structure ScalarLayers (V : Type*) [AddCommGroup V] [Module ℂ V] where
  W : ℕ → Submodule ℂ V
  bot : W 0 = ⊥
  mono : Monotone W
  exhaust : ∀ x, ∃ j, x ∈ W j
  r : ℕ → ℂ
  nonzero : ∀ j, r j ≠ 0

namespace ScalarLayers
variable (D : ScalarLayers V) (ρ : G →* Module.End ℂ V)

def Acts (A : G) : Prop :=
  ∀ j x, x ∈ D.W (j+1) → ρ A x - D.r j • x ∈ D.W j

variable {D ρ} {A B : G}

theorem Acts.inv_stable (h : D.Acts ρ B) (j : ℕ) (x : V) (hx : x ∈ D.W j) :
    ρ B⁻¹ x ∈ D.W j := by
  induction j generalizing x with
  | zero =>
    rw [D.bot, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _
  | succ j ih =>
    have he := ih _ (h j x hx)
    rw [map_sub, map_smul, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Module.End.one_apply] at he
    apply ((D.W (j+1)).smul_mem_iff (D.nonzero j)).mp
    have h' := (D.W (j+1)).sub_mem hx (D.mono (Nat.le_succ j) he)
    rwa [sub_sub_cancel] at h'

theorem Acts.lower (ha : D.Acts ρ A) (hb : D.Acts ρ B)
    (j : ℕ) (x : V) (hx : x ∈ D.W (j+1)) :
    (ρ (B⁻¹ * A) - 1) x ∈ D.W j := by
  have hz := (D.W j).sub_mem (ha j x hx) (hb j x hx)
  rw [sub_sub_sub_cancel_right] at hz
  have he := hb.inv_stable _ _ hz
  rw [map_sub, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
    ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at he
  rw [LinearMap.sub_apply, Module.End.one_apply]
  exact he

theorem Acts.unipotent (ha : D.Acts ρ A) (hb : D.Acts ρ B) (x : V) :
    x ∈ (ρ (B⁻¹ * A)).maxGenEigenspace 1 := by
  obtain ⟨j,hj⟩ := D.exhaust x
  refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨j, ?_⟩
  rw [one_smul]
  induction j generalizing x with
  | zero =>
    rw [D.bot, Submodule.mem_bot] at hj
    rw [pow_zero, Module.End.one_apply, hj]
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply]
    exact ih _ (ha.lower hb j _ hj)

theorem Acts.coefficient (ha : D.Acts ρ A) (hb : D.Acts ρ B)
    (x : V) (L : V →ₗ[ℂ] ℂ) :
    ∃ p : ℂ[X], ∀ j : ℕ, L (ρ ((B⁻¹ * A)^j) x) = p.eval (j : ℂ) := by
  obtain ⟨p,hp⟩ := ExpOrbit.generalized (ρ (B⁻¹ * A)) 1 x (ha.unipotent hb x) L
  exact ⟨p, fun j => by simpa only [map_pow, Units.val_one, one_pow, one_mul] using hp j⟩

end ScalarLayers

variable {ρ : G →* Module.End ℂ V} {ν : I → ℂˣ → G} {F : G → ℂ}

/-- Each variable reads one matrix coefficient of the representation or
of its inverse. The polynomial need only agree with F on the generated words. -/
structure Readout (ν : I → ℂˣ → G) (ρ : G →* Module.End ℂ V) (F : G → ℂ) where
  ι : Type
  x : ι → V
  L : ι → V →ₗ[ℂ] ℂ
  inv : ι → Bool
  p : MvPolynomial ι Numbers.k
  read : ∀ g ∈ words ν,
    F g = MvPolynomial.aeval (fun i => L i (ρ (if inv i then g⁻¹ else g) (x i))) p

variable {D : ScalarLayers V} {A B : G}

theorem Readout.powers (R : Readout ν ρ F) (ha : D.Acts ρ A) (hb : D.Acts ρ B)
    (hw : B⁻¹ * A ∈ words ν) :
    ∃ p : ℂ[X], ∀ j : ℕ, F ((B⁻¹ * A)^j) = p.eval (j : ℂ) := by
  let c (j : ℕ) (i : R.ι) :=
    R.L i (ρ (if R.inv i then ((B⁻¹ * A)^j)⁻¹ else (B⁻¹ * A)^j) (R.x i))
  have hc (i : R.ι) : ∃ p : ℂ[X], ∀ j : ℕ, c j i = p.eval (j : ℂ) := by
    cases h : R.inv i
    · simpa [c,h] using ha.coefficient hb (R.x i) (R.L i)
    · simpa [c,h, ← inv_pow] using hb.coefficient ha (R.x i) (R.L i)
  have aux (q : MvPolynomial R.ι Numbers.k) :
      ∃ p : ℂ[X], ∀ j : ℕ, MvPolynomial.aeval (c j) q = p.eval (j : ℂ) := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      exact ⟨C (algebraMap Numbers.k ℂ a), fun j => by rw [MvPolynomial.aeval_C, eval_C]⟩
    | add q r hq hr =>
      obtain ⟨u,hu⟩ := hq
      obtain ⟨v,hv⟩ := hr
      exact ⟨u+v, fun j => by rw [map_add,hu,hv,eval_add]⟩
    | mul_X q i hq =>
      obtain ⟨u,hu⟩ := hq
      obtain ⟨v,hv⟩ := hc i
      exact ⟨u*v, fun j => by rw [map_mul,hu,MvPolynomial.aeval_X,hv,eval_mul]⟩
  obtain ⟨p,hp⟩ := aux R.p
  exact ⟨p,fun j => (R.read _ ((words ν).pow_mem hw j)).trans (hp j)⟩

theorem Readout.compare (R : Readout ν ρ F) (hn : F 1 ≠ 0)
    (ha : D.Acts ρ A) (hb : D.Acts ρ B) (hw : B⁻¹ * A ∈ words ν)
    {a b : ℂ} (ea : ∀ g ∈ words ν, F (A * g) = a * F g)
    (eb : ∀ g ∈ words ν, F (B * g) = b * F g) : a = b := by
  obtain ⟨p,hp⟩ := R.powers ha hb hw
  have hp0 : p ≠ 0 := by
    intro h
    apply hn
    simpa [h] using hp 0
  symm
  apply shift_multiplier hp0
  intro j
  rw [← Nat.cast_succ, ← hp, ← hp, ← eb _ ((words ν).pow_mem hw _),
    ← ea _ ((words ν).pow_mem hw _),pow_succ', ← mul_assoc,mul_inv_cancel_left]

def twoUnit : ℂˣ := Units.mk0 2 (by norm_num)

def pair (ν : I → ℂˣ → G) (i j : I) : G := ν i twoUnit * ν j twoUnit

theorem pair_mem (ν : I → ℂˣ → G) (i j : I) : pair ν i j ∈ words ν :=
  (words ν).mul_mem (mem_words ν _ _) (mem_words ν _ _)

theorem pair_inv_mem (h : ∀ i t, ν i t⁻¹ = (ν i t)⁻¹) (i j : I) :
    (pair ν i j)⁻¹ ∈ words ν := by
  rw [pair,mul_inv_rev,← h,← h]
  exact (words ν).mul_mem (mem_words ν _ _) (mem_words ν _ _)

variable {n : I → ℕ}

theorem Eigen.pair_mul (e : Eigen ν F n) (i j : I) (g : G) (hg : g ∈ words ν) :
    F (pair ν i j * g) = (2 : ℂ) ^ (n i + n j) * F g := by
  rw [pair,mul_assoc,e _ _ _ ((words ν).mul_mem (mem_words ν _ _) hg),e _ _ _ hg,
    pow_add,mul_assoc]
  rfl

theorem Eigen.equal_sums (e : Eigen ν F n) (R : Readout ν ρ F) (hn : F 1 ≠ 0)
    (hi : ∀ i t, ν i t⁻¹ = (ν i t)⁻¹) {i j l m : I}
    (ha : D.Acts ρ (pair ν i j)) (hb : D.Acts ρ (pair ν l m)) :
    n i + n j = n l + n m := by
  have h := R.compare hn ha hb ((words ν).mul_mem (pair_inv_mem hi l m) (pair_mem ν i j))
    (e.pair_mul i j) (e.pair_mul l m)
  apply Nat.pow_right_injective (a := 2) (by decide)
  apply Nat.cast_injective (R := ℂ)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

open Numbers.Galois

/-- All pairs, and hence the descent to CM labels, can be checked on
the graded pieces. No character group or abelianization is used. -/
theorem Eigen.allPairs (e : Eigen ν F n) (R : Readout ν ρ F) (hn : F 1 ≠ 0)
    (hi : ∀ i t, ν i t⁻¹ = (ν i t)⁻¹) (dir : Γ → I)
    (hw : ∀ g : AutK, ∃ D : ScalarLayers V, ∀ h : AutK,
      D.Acts ρ (pair ν (dir (embed (g*h))) (dir (embed (g*conjK*h))))) :
    AllPairs (n ∘ dir) := by
  intro g
  obtain ⟨D,hD⟩ := hw g
  exact ⟨_,fun h => e.equal_sums R hn hi (hD h) (hD 1)⟩

theorem Eigen.regular (e : Eigen ν F n) (R : Readout ν ρ F) (hn : F 1 ≠ 0)
    (hi : ∀ i t, ν i t⁻¹ = (ν i t)⁻¹) (dir : Γ → I)
    (hw : ∀ g : AutK, ∃ D : ScalarLayers V, ∀ h : AutK,
      D.Acts ρ (pair ν (dir (embed (g*h))) (dir (embed (g*conjK*h)))))
    (hf : FiniteInputs (n ∘ dir)) :
    ok (n ∘ dir) ∧ ∃ w, CM.Weight c w (n ∘ dir) :=
  (ok_weight_iff_allPairs _).mpr ⟨hf,e.allPairs R hn hi dir hw⟩

end PeriodFactor.OrbitDegree
