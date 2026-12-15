import PeriodFactor.OrbitPair
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Pairing by polarization on a pure quotient

The order of the conjugations matters. On a pure Hodge structure, two
conjugated operators indexed by g*h and g*c*h need not have scalar product
on the entire space. The necessary equality is only on their common
eigenlines. Transport the eigenvector by g⁻¹ and pair it with its complex
conjugate. The polarization is nonzero there and is scaled by a constant.

The orthogonal complement argument below also treats eigenvectors modulo
any invariant complex subspace, without any rationality hypothesis on it.
-/

noncomputable section
namespace PeriodFactor.OrbitDegree
open Numbers.Galois
variable {I V : Type*} [Group I] [AddCommGroup V] [Module ℂ V]

/-- The single parameter 2 suffices. The maps s transport rational scalar
multiples, C is complex conjugation, and B is bilinear. -/
structure Polarized (I V : Type*) [Group I] [AddCommGroup V] [Module ℂ V] (c : I) where
  invol : c⁻¹ = c
  T : I → V ≃ₗ[ℂ] V
  s : I → V ≃+ V
  C : V →ₛₗ[starRingEnd ℂ] V
  conj : ∀ x, C x = s c x
  twist : ∀ g h x, T (g*h) (s g x) = s g (T h x)
  B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ
  r : ℂ
  sim : ∀ i x y, B (T i x) (T i y) = r * B x y
  definite : ∀ x, x ≠ 0 → ∀ z : ℂ, T 1 x = z • x → B (C x) x ≠ 0

namespace Polarized
variable {c : I} (P : Polarized I V c)

private lemma smul_nat (f : V ≃+ V) (n : ℕ) (x : V) :
    f ((2 : ℂ)^n • x) = (2 : ℂ)^n • f x := by
  simpa only [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat] using
    map_nsmul f (2 ^ n) x

theorem sums {v : V} (hv : v ≠ 0) {n : I → ℕ}
    (ev : ∀ i, P.T i v = (2 : ℂ)^n i • v) (g h : I) :
    (2 : ℂ)^(n (g*h) + n (g*c*h)) = P.r := by
  let u := (P.s g).symm v
  have eu (i : I) : P.T i u = (2 : ℂ)^n (g*i) • u := by
    apply (P.s g).injective
    rw [← P.twist, smul_nat, show P.s g u = v from (P.s g).apply_symm_apply _, ev]
  have hu : u ≠ 0 := by
    intro he
    exact hv (((P.s g).apply_symm_apply v).symm.trans (by change P.s g u = 0; rw [he,map_zero]))
  have ec : P.T h (P.C u) = (2 : ℂ)^n (g*c*h) • P.C u := by
    have hs := P.twist c (c*h) u
    rw [show c*(c*h) = h by nth_rw 1 [← P.invol]; rw [inv_mul_cancel_left],
      eu, smul_nat, ← mul_assoc] at hs
    rw [P.conj]
    exact hs
  have hp := P.sim h (P.C u) u
  rw [ec,eu,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    ← mul_assoc, ← pow_add] at hp
  exact mul_right_cancel₀ (P.definite _ hu _ (eu 1)) hp

variable [FiniteDimensional ℂ V]

private lemma semi_surj {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : W →ₛₗ[starRingEnd ℂ] Module.Dual ℂ W) (hf : Function.Injective f) :
    Function.Surjective f := by
  let b := (Module.finBasis ℂ W).equivFun
  let J : W → W := fun x => b.symm (fun i => star (b x i))
  have JJ (x : W) : J (J x) = x := by simp [J]
  let L : W →ₗ[ℂ] Module.Dual ℂ W :=
    { toFun := fun x => f (J x)
      map_add' := by
        intro x y
        have ht : J (x + y) = J x + J y := by
          apply b.injective
          ext i
          simp [J]
        rw [ht, map_add]
      map_smul' := by
        intro a x
        have ht : J (a • x) = star a • J x := by
          apply b.injective
          ext i
          simp [J]
        rw [ht, map_smulₛₗ]
        simp }
  have hi : Function.Injective L :=
    hf.comp (show Function.LeftInverse J J from JJ).injective
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi
  intro y
  obtain ⟨x,hx⟩ := hs y
  exact ⟨J x,hx⟩

variable (U : Submodule ℂ V)
    (st : ∀ i x, x ∈ U → P.T i x ∈ U)

def perp : Submodule ℂ V :=
  LinearMap.ker ((U.subtype.dualMap.comp P.B).comp P.C)

omit [FiniteDimensional ℂ V] in
theorem perp_iff (x : V) : x ∈ P.perp U ↔ ∀ y ∈ U, P.B (P.C x) y = 0 := by
  rw [perp,LinearMap.mem_ker]
  constructor
  · intro h y hy
    exact LinearMap.congr_fun h ⟨y,hy⟩
  · intro h
    exact LinearMap.ext (fun y => h y.1 y.2)

include st

theorem perp_stable (i : I) (x : V) (hx : x ∈ P.perp U) : P.T i x ∈ P.perp U := by
  rw [P.perp_iff] at *
  intro y hy
  let e := (P.T (c*i)).toLinearMap.restrict (p := U) (q := U) (st _)
  have he : Function.Injective e := by
    intro a b h
    exact Subtype.ext ((P.T _).injective (congrArg Subtype.val h))
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective he ⟨y,hy⟩
  have hy' : P.T (c*i) z = y := congrArg Subtype.val hz
  rw [← hy', P.conj, ← P.twist, P.sim, ← P.conj, hx _ z.property, mul_zero]

theorem perp_disjoint : Disjoint U (P.perp U) := by
  by_contra hn
  let N := U ⊓ P.perp U
  haveI : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr (mt disjoint_iff.mpr hn)
  let f : Module.End ℂ N := (P.T 1).toLinearMap.restrict (fun x hx =>
    ⟨st _ x hx.1, P.perp_stable U st _ x hx.2⟩)
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue f
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  have nx : (x : V) ≠ 0 := fun h => hx.2 (Subtype.ext h)
  have ex : P.T 1 x = z • (x : V) := congrArg Subtype.val hx.apply_eq_smul
  exact P.definite _ nx _ ex ((P.perp_iff U _).mp x.property.2 _ x.property.1)

theorem split (v : V) : ∃ x ∈ P.perp U, v-x ∈ U := by
  let f : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ U := (U.subtype.dualMap.comp P.B).comp P.C
  have hi : Function.Injective (f.domRestrict U) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    exact Subtype.ext (Submodule.disjoint_def.mp (P.perp_disjoint U st) _ x.property hx)
  obtain ⟨u,hu⟩ := semi_surj _ hi (f v)
  change f u = f v at hu
  refine ⟨v-u,show v-↑u ∈ LinearMap.ker f from ?_,?_⟩
  · rw [LinearMap.mem_ker,map_sub,hu,sub_self]
  · rw [sub_sub_cancel]
    exact u.property

theorem lift {v : V} (hv : v ∉ U) {n : I → ℕ}
    (ev : ∀ i, P.T i v - (2 : ℂ)^n i • v ∈ U) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, P.T i x = (2 : ℂ)^n i • x := by
  obtain ⟨x,hx,hu⟩ := P.split U st v
  refine ⟨x,fun h => hv (by simpa [h] using hu),fun i => ?_⟩
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp (P.perp_disjoint U st)
  · have h := U.sub_mem (ev i) (U.sub_mem (st i _ hu) (U.smul_mem ((2:ℂ)^n i) hu))
    rw [map_sub,smul_sub] at h
    convert h using 1
    abel
  · exact (P.perp U).sub_mem (P.perp_stable U st i _ hx) ((P.perp U).smul_mem _ hx)

end Polarized

/-- One finite-dimensional pure quotient. The map π may be extended
arbitrarily outside the upper subspace. -/
structure PureLayer (c : I) (T : I → Module.End ℂ V)
    (lower upper : Submodule ℂ V) where
  E : Type
  [add : AddCommGroup E]
  [modE : Module ℂ E]
  [fin : FiniteDimensional ℂ E]
  P : Polarized I E c
  π : V →ₗ[ℂ] E
  kernel : ∀ x ∈ upper, π x = 0 → x ∈ lower
  equivariant : ∀ i x, x ∈ upper → P.T i (π x) = π (T i x)

attribute [instance] PureLayer.add PureLayer.modE PureLayer.fin

structure PolarizedLayers (c : I) (T : I → Module.End ℂ V) where
  W : ℕ → Submodule ℂ V
  bot : W 0 = ⊥
  exhaust : ∀ x, ∃ j, x ∈ W j
  stable : ∀ j i x, x ∈ W j → T i x ∈ W j
  layer : ∀ j, PureLayer c T (W j) (W (j+1))

namespace PolarizedLayers
variable {c : I} {T : I → Module.End ℂ V} (D : PolarizedLayers c T)

include D in
theorem sums (N : Submodule ℂ V) (st : ∀ i x, x ∈ N → T i x ∈ N)
    {v : V} (hv : v ∉ N) {n : I → ℕ}
    (ev : ∀ i, T i v - (2 : ℂ)^n i • v ∈ N) :
    ∃ r : ℂ, ∀ g h : I, (2 : ℂ)^(n (g*h) + n (g*c*h)) = r := by
  obtain ⟨j,hj⟩ := D.exhaust v
  induction j generalizing v with
  | zero =>
    rw [D.bot, Submodule.mem_bot] at hj
    exact (hv (hj.symm ▸ N.zero_mem)).elim
  | succ j ih =>
    let L := D.layer j
    let U := (N ⊓ D.W (j+1)).map L.π
    by_cases h : L.π v ∈ U
    · obtain ⟨u,⟨hu,hw⟩,he⟩ := Submodule.mem_map.mp h
      have hlow := L.kernel (v-u) ((D.W (j+1)).sub_mem hj hw)
        (by rw [map_sub,he,sub_self])
      have hm : v-u ∉ N := fun hz => hv (by simpa using N.add_mem hz hu)
      refine ih hm (fun i => ?_) hlow
      rw [map_sub,smul_sub]
      convert N.sub_mem (ev i) (N.sub_mem (st i u hu) (N.smul_mem ((2:ℂ)^n i) hu)) using 1
      abel
    · have stable (i : I) (x : L.E) (hx : x ∈ U) : L.P.T i x ∈ U := by
        obtain ⟨u,⟨hu,hw⟩,rfl⟩ := Submodule.mem_map.mp hx
        exact Submodule.mem_map.mpr
          ⟨_,⟨st i u hu,D.stable _ i u hw⟩,(L.equivariant i u hw).symm⟩
      have eig (i : I) : L.P.T i (L.π v) - (2:ℂ)^n i • L.π v ∈ U := by
        rw [L.equivariant i v hj, ← map_smul, ← map_sub]
        exact Submodule.mem_map.mpr ⟨_,⟨ev i,(D.W _).sub_mem
          (D.stable _ i v hj) ((D.W _).smul_mem _ hj)⟩,rfl⟩
      obtain ⟨u,hu,eu⟩ := L.P.lift U stable h eig
      exact ⟨_,L.P.sums hu eu⟩

end PolarizedLayers

variable {G : Type*} [Group G] {ν : I → ℂˣ → G} {F : G → ℂ} {n : I → ℕ}

/-- One matrix coefficient of a filtered representation. Polynomials in
matrix entries can be linearized using tensor powers and direct sums. -/
structure LinearReading (ν : I → ℂˣ → G) (F : G → ℂ) (c : I) where
  V : Type
  [add : AddCommGroup V]
  [modV : Module ℂ V]
  ρ : G →* Module.End ℂ V
  x : V
  L : V →ₗ[ℂ] ℂ
  read : ∀ g ∈ words ν, F g = L (ρ g x)
  layers : PolarizedLayers c (fun i => ρ (ν i twoUnit))

attribute [instance] LinearReading.add LinearReading.modV

theorem Eigen.polarized_sums (e : Eigen ν F n) (hn : F 1 ≠ 0)
    {c : I} (R : LinearReading ν F c) :
    ∃ r : ℂ, ∀ g h : I, (2 : ℂ)^(n (g*h) + n (g*c*h)) = r := by
  let N : Submodule ℂ R.V :=
    { carrier := {x | ∀ g ∈ words ν, R.L (R.ρ g x) = 0}
      zero_mem' := fun _ _ => by simp
      add_mem' := fun {x y} hx hy g hg => by rw [map_add,map_add,hx g hg,hy g hg,zero_add]
      smul_mem' := fun a x hx g hg => by rw [map_smul,map_smul,hx g hg,smul_zero] }
  refine R.layers.sums N ?_ (v := R.x) ?_ ?_
  · intro i x hx g hg
    have h := hx _ ((words ν).mul_mem hg (mem_words ν i twoUnit))
    rwa [map_mul,Module.End.mul_apply] at h
  · intro hx
    exact hn ((R.read 1 (words ν).one_mem).trans (hx _ (words ν).one_mem))
  · intro i g hg
    have hi := mem_words ν i twoUnit
    change R.L (R.ρ g (R.ρ (ν i twoUnit) R.x - (2:ℂ)^n i • R.x)) = 0
    rw [map_sub,map_sub,map_smul,map_smul,← Module.End.mul_apply,← map_mul,
      ← R.read _ ((words ν).mul_mem hg hi), ← R.read _ hg, smul_eq_mul,sub_eq_zero]
    apply mul_right_cancel₀ hn
    have he := e i twoUnit 1 (words ν).one_mem
    rw [mul_one] at he
    rw [e.character hg hi,he,mul_left_comm,← mul_assoc]
    rfl

/-- Pass from arbitrary automorphisms to algebraic embeddings.
Only surjectivity of the restriction homomorphism is needed. -/
theorem Eigen.polarized_pairs (e : Eigen ν F n) (hn : F 1 ≠ 0)
    {c : I} (R : LinearReading ν F c)
    (res : I →* AutK) (onto : Function.Surjective res) (hc : res c = conjK)
    {w : Γ → ℕ} (hw : ∀ i, n i = w (embed (res i))) : AllPairs w := by
  obtain ⟨r,hr⟩ := e.polarized_sums hn R
  intro g
  obtain ⟨a,rfl⟩ := onto g
  refine ⟨n (a*1) + n (a*c*1), fun h => ?_⟩
  obtain ⟨b,rfl⟩ := onto h
  apply Nat.pow_right_injective (a := 2) (by decide)
  apply Nat.cast_injective (R := ℂ)
  have he := (hr a b).trans (hr a 1).symm
  rw [hw (a*b),hw (a*c*b),map_mul,map_mul,map_mul,hc] at he
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using he

end PeriodFactor.OrbitDegree
