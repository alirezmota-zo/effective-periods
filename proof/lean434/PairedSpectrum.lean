import DyadicWeights
import PeriodFactor.OrbitLayers

/-! # Tate weights by testing the common spectrum only

The comparison and finite-input tests are restricted to simultaneous
eigenvectors. Finite normalized samples and polarized layers on words
of doublings give sufficient conditions for these spectral tests.
-/

noncomputable section
namespace PeriodFactor.Numbers
open Polynomial Galois HodgeWords OrbitDegree

variable {I : Type}

/-- Only the exponents on simultaneous eigenvectors must descend. -/
def SpectrumTest (F : I → P →ₐ[k] P) (dir : Γ → I) (label : I → Γ) : Prop :=
  ∀ a : P, a ≠ 0 → ∀ n : I → ℕ, (∀ i, F i a = (2:P)^n i * a) →
    n = (n ∘ dir) ∘ label ∧ FiniteInputs (n ∘ dir) ∧ AllPairs (n ∘ dir)

structure PairedSpectrum (F : I → P →ₐ[k] P) where
  dir : Γ → I
  label : I → Γ
  section_dir : ∀ γ, label (dir γ) = γ
  spectrum : SpectrumTest F dir label
  orbit : ∀ (a b : P) (x y : ℂ),
    (∀ l : List I, x * (act2 F l a : ℂ) + y * (act2 F l b : ℂ) = 0) →
    x * genericPoint a + y * genericPoint b = 0
  types : CMFrames F label

variable {F : I → P →ₐ[k] P}

/-- The earlier word comparison criteria imply the spectral test. -/
theorem DyadicOrbit.spectral (D : DyadicOrbit F) : SpectrumTest F D.dir D.label := by
  intro a ha n he
  have ev (l : List I) : act2 F l a = (2:P)^(l.map n).sum * a := by
    induction l with
    | nil => simp [act2]
    | cons i l ih =>
      change F i (act2 F l a) = _
      rw [ih, map_mul, map_pow, map_ofNat, he, List.map_cons, List.sum_cons,
        pow_add, mul_left_comm, mul_assoc]
  have compare {s t : List I} (h : DyadicCompare F s t) : (s.map n).sum = (t.map n).sum := by
    have e := h a ha fun l r p => by rw [ev, ev, (p.map n).sum_eq]
    rw [ev, ev] at e
    exact two_exp_inj (mul_right_cancel₀ ha e)
  refine ⟨?_, ?_, ?_⟩
  · funext i
    simpa using compare (D.same i)
  · obtain ⟨s, hs⟩ := D.local_labels a
    refine ⟨s, fun γ δ h => ?_⟩
    have e := hs γ δ h
    rw [he, he] at e
    exact two_exp_inj (mul_right_cancel₀ ha e)
  · intro g
    refine ⟨n (D.dir (embed (g*1))) + n (D.dir (embed (g*conjK*1))), fun h => ?_⟩
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Function.comp_apply] using compare (D.paired g h 1)

def DyadicOrbit.toSpectrum (D : DyadicOrbit F) : PairedSpectrum F :=
  ⟨D.dir, D.label, D.section_dir, D.spectral, D.orbit, D.types⟩

namespace SpectrumTest

/-- Only one normalized reading must depend on finitely many algebraic
inputs. The readings may be twisted separately in each direction. -/
structure Sample (F : I → P →ₐ[k] P) (label : I → Γ) (a : P) where
  L : P →+ ℂ
  one : L a = 1
  twist : I → ℂ →+* ℂ
  finite : ∃ s : Finset k, ∀ i j, (∀ z ∈ s, label i z = label j z) →
    twist i (L (F i a)) = twist j (L (F j a))

/-- A matrix coefficient on positive words, with either direct or
inverse indexing of algebraic embeddings. -/
structure PolarizedWords (F : I → P →ₐ[k] P) (dir : Γ → I) (a : P) where
  V : Type
  [add : AddCommGroup V]
  [modV : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  ρ : AutK → Module.End ℂ V
  x : V
  L : V →ₗ[ℂ] ℂ
  δ : AutK → AutK
  which : δ = id ∨ δ = Inv.inv
  read : ∀ l : List AutK,
    (act2 F (l.map fun g => dir (embed (δ g))) a : ℂ) = L ((l.map ρ).prod x)
  layers : PolarizedLayers conjK ρ

attribute [instance] PolarizedWords.add PolarizedWords.modV PolarizedWords.finite

variable {a : P} {dir : Γ → I} {label : I → Γ} {n : I → ℕ}

theorem Sample.descend (S : Sample F label a) (hd : ∀ γ, label (dir γ) = γ)
    (he : ∀ i, F i a = (2:P)^n i * a) :
    n = (n ∘ dir) ∘ label ∧ FiniteInputs (n ∘ dir) := by
  obtain ⟨s, hs⟩ := S.finite
  have e (i : I) : S.twist i (S.L (F i a)) = ((2^n i : ℕ) : ℂ) := by
    have h : F i a = (2^n i : ℕ) • a := by
      rw [he, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [h, map_nsmul, S.one, nsmul_eq_mul, mul_one, map_natCast]
  have eq (i j : I) (h : ∀ z ∈ s, label i z = label j z) : n i = n j := by
    have hh := hs i j h
    rw [e, e] at hh
    exact Nat.pow_right_injective (a := 2) (by decide) (Nat.cast_injective (R := ℂ) hh)
  exact ⟨funext fun i => eq i (dir (label i)) (by rw [hd]; intros; rfl),
    s, fun γ δ h => eq (dir γ) (dir δ) (by rwa [hd, hd])⟩

private theorem word_power (F : I → P →ₐ[k] P) (l : List I) (m : ℕ) (a : P) :
    act2 F l ((2:P)^m * a) = (2:P)^m * act2 F l a := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change F i (act2 F l _) = (2:P)^m * F i (act2 F l a)
    rw [ih, map_mul, map_pow, map_ofNat]

theorem PolarizedWords.pairs (R : PolarizedWords F dir a) (ha : a ≠ 0)
    (he : ∀ i, F i a = (2:P)^n i * a) : AllPairs (n ∘ dir) := by
  let j (g : AutK) := dir (embed (R.δ g))
  let N : Submodule ℂ R.V :=
    { carrier := {x | ∀ l : List AutK, R.L ((l.map R.ρ).prod x) = 0}
      zero_mem' := fun _ => by simp
      add_mem' := fun {x y} hx hy l => by rw [map_add, map_add, hx l, hy l, zero_add]
      smul_mem' := fun b x hx l => by rw [map_smul, map_smul, hx l, smul_zero] }
  have st (i : AutK) (x : R.V) (hx : x ∈ N) : R.ρ i x ∈ N := by
    intro l
    have h := hx (l ++ [i])
    rwa [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Module.End.mul_apply] at h
  have hn : R.x ∉ N := by
    intro hx
    exact ha (Subtype.ext ((R.read []).trans (hx [])))
  have ev (i : AutK) : R.ρ i R.x - (2:ℂ)^n (j i) • R.x ∈ N := by
    intro l
    have h := R.read (l ++ [i])
    rw [List.map_append, List.map_append, List.prod_append, List.map_cons, List.map_cons,
      List.map_nil, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Module.End.mul_apply] at h
    have eq : act2 F (l.map j ++ [j i]) a = (2:P)^n (j i) * act2 F (l.map j) a := by
      change (l.map j ++ [j i]).foldr (fun z b => F z b) a = _
      rw [List.foldr_append, List.foldr_cons, List.foldr_nil, he]
      exact word_power _ _ _ _
    change R.L ((l.map R.ρ).prod (R.ρ i R.x - (2:ℂ)^n (j i) • R.x)) = 0
    rw [map_sub, map_sub, map_smul, map_smul, ← h, ← R.read, smul_eq_mul, sub_eq_zero]
    change P.val (act2 F (l.map j ++ [j i]) a) = _ * P.val (act2 F (l.map j) a)
    rw [eq, map_mul, map_pow, map_ofNat]
  obtain ⟨r, hr⟩ := R.layers.sums N st hn (n := n ∘ j) ev
  let w := n (j (1*1)) + n (j (1*conjK*1))
  have hw (g h : AutK) : n (j (g*h)) + n (j (g*conjK*h)) = w := by
    apply Nat.pow_right_injective (a := 2) (by decide)
    apply Nat.cast_injective (R := ℂ)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using! (hr g h).trans (hr 1 1).symm
  intro g
  refine ⟨w, fun h => ?_⟩
  rcases R.which with hδ | hδ
  · simpa only [j, hδ, id_eq, Function.comp_apply] using hw g h
  · have hc : conjK⁻¹ = conjK := by
      apply inv_eq_iff_mul_eq_one.mpr
      apply AlgEquiv.ext
      intro x
      exact Subtype.ext (Complex.conj_conj _)
    simpa only [j, hδ, mul_inv_rev, inv_inv, hc, ← mul_assoc, Function.comp_apply]
      using hw h⁻¹ g⁻¹

theorem of_polarized (hd : ∀ γ, label (dir γ) = γ)
    (sample : ∀ a : P, a ≠ 0 → Nonempty (Sample F label a))
    (pure : ∀ a : P, a ≠ 0 → Nonempty (PolarizedWords F dir a)) :
    SpectrumTest F dir label := by
  intro a ha n he
  obtain ⟨S⟩ := sample a ha
  obtain ⟨R⟩ := pure a ha
  obtain ⟨hn, hf⟩ := S.descend hd he
  exact ⟨hn, hf, R.pairs ha he⟩

end SpectrumTest

namespace PairedSpectrum
variable (D : PairedSpectrum F) (T : I → Moving.Grading k P)
    (hf : ∀ i a, ((T i).H a).eval 2 = F i a) (ht : ∀ i, F i tau = 2 * tau) {a : P}

def weight (a : P) (γ : Γ) : ℕ := ((T (D.dir γ)).H a).natDegree

include D hf in
theorem linear : LinearOrbit (fun i => (T i).H) := by
  intro a b x y h
  apply D.orbit a b x y
  intro l
  rw [act2_eq (H := fun i => (T i).H) hf, act2_eq (H := fun i => (T i).H) hf]
  exact h _

include hf ht in
theorem descend (ha : TateDiv a) :
    Eigen (fun i => (T i).H) a (D.weight T a ∘ D.label) ∧
      ok (D.weight T a) ∧ ∃ s, CM.Weight c s (D.weight T a) := by
  let n := fun i => ((T i).H a).natDegree
  have e : Eigen (fun i => (T i).H) a n := DyadicOrbit.eigen T hf ht ha
  have he (i) : F i a = (2:P)^n i * a := by
    rw [← hf, e i, eval_monomial, mul_comm]
  obtain ⟨eq, reg⟩ := D.spectrum a (HodgeData.nonzero ha) n he
  exact ⟨eq ▸ e, (ok_weight_iff_allPairs _).mpr reg⟩

include hf in
theorem witness {n : Γ → ℕ} (hn : ok n) (hw : CM.Weight c 1 n) :
    ∃ a : P, a ≠ 0 ∧ Eigen (fun i => (T i).H) a (n ∘ D.label) := by
  obtain ⟨K, hK, hm, m, hmw, rfl⟩ := (ok_weight_iff_CM _ _).mp ⟨hn, hw⟩
  exact D.types.types T hf K hK hm m hmw

include hf ht in
theorem type_dvd {n : Γ → ℕ} (hn : ok n) (hw : CM.Weight c 1 n) :
    ∃ a : P, a ∣ tau ∧ D.weight T a = n := by
  obtain ⟨a, ha, ea⟩ := D.witness T hf hn hw
  have hcomp : CM.Weight c 1 (fun γ => 1 - n γ) := by
    intro γ
    have := hw γ
    dsimp only
    omega
  obtain ⟨b, hb, eb⟩ := D.witness T hf (sub_ok (const_ok 1) hn) hcomp
  have e : Eigen (fun i => (T i).H) (a*b) (fun _ => 1) := by
    intro i
    have hx := hw (D.label i)
    rw [map_mul, ea i, eb i, monomial_mul_monomial]
    simp only [Function.comp_apply]
    rw [show n (D.label i) + (1 - n (D.label i)) = 1 by omega]
  obtain ⟨u, hu⟩ := (D.linear T hf).proportional tau_ne_zero (mul_ne_zero ha hb)
    (n := fun _ => 1) (DyadicOrbit.tate T hf ht) e
  refine ⟨a, ⟨algebraMap k P ↑u * b, hu.trans (mul_left_comm _ _ _)⟩, ?_⟩
  funext γ
  rw [weight, ea, Function.comp_apply, D.section_dir, natDegree_monomial_eq _ ha]

def weights : TateWeights where
  w := D.weight T
  tate := by
    funext γ
    rw [weight, DyadicOrbit.tate T hf ht, natDegree_monomial_eq _ tau_ne_zero]
  mul := by
    intro a b ha hb
    funext γ
    have hn {x : P} (hx : TateDiv x) : (T (D.dir γ)).H x ≠ 0 := by
      intro h
      exact HodgeData.nonzero hx (by rw [← (T (D.dir γ)).one x, h, eval_zero])
    simp only [weight, map_mul, natDegree_mul (hn ha) (hn hb)]
  regular := fun ha => (D.descend T hf ht ha).2
  scalar := by
    intro a b ha hb e
    have ea := (D.descend T hf ht ha).1
    rw [e] at ea
    exact (D.linear T hf).proportional (HodgeData.nonzero ha) (HodgeData.nonzero hb)
      ea (D.descend T hf ht hb).1
  types := fun _ => D.type_dvd T hf ht

include D hf ht in
theorem nonempty : Nonempty TateWeights := ⟨D.weights T hf ht⟩

end PairedSpectrum
end PeriodFactor.Numbers

