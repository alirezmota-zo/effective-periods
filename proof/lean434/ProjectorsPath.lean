import ProjectorsPowers
import ProjectorsTwist
import DescentMatrix

/-!
# The polynomial unipotent path lies in the right group

Polynomial coordinates on the general linear group involve the entries of a
matrix and of its inverse. Both sets of entries interpolate polynomially. A
Zariski open set meeting the resulting path meets it at all but finitely
many natural parameters. Thus a closed subgroup containing every natural
power contains the entire path.
-/
noncomputable section
namespace NumericalBridge.Projectors
open OAI.NumberTheory.Transcendence.Groups Matrix ReflectionPoint TriangularDescent
open Polynomial Filter
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

private def polynomials {X : Type} (f : ℂ → X) : Subalgebra ℂ (X → ℂ) where
  carrier := {g | ∃ p : Polynomial ℂ, ∀ z : ℂ, g (f z) = p.eval z}
  add_mem' := by
    rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q, fun z => by rw [Pi.add_apply, hp, hq, eval_add]⟩
  mul_mem' := by
    rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p*q, fun z => by rw [Pi.mul_apply, hp, hq, eval_mul]⟩
  algebraMap_mem' r := ⟨C r, fun z => (eval_C (x := z)).symm⟩
  zero_mem' := ⟨0, fun _ => eval_zero.symm⟩
  one_mem' := ⟨1, fun _ => eval_one.symm⟩

private theorem polynomials_pi {X I : Type} [Preaffine X] (f : ℂ → I → X)
    (hf : ∀ i, coords X ≤ polynomials (fun z => f z i)) : coords (I → X) ≤ polynomials f := by
  change (⨆ i : I, (coords X).map (functionPull (fun x : I → X => x i))) ≤ _
  apply iSup_le
  rintro i _ ⟨g, hg, rfl⟩
  exact hf i hg

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem polynomials_matrix (f : ℂ → Matrix ι ι ℂ) (hf : Poly f) :
    coords (Matrix ι ι ℂ) ≤ polynomials f := by
  apply polynomials_pi (fun z i j => f z i j)
  intro i
  apply polynomials_pi
  intro j
  apply Algebra.adjoin_le
  rintro _ rfl
  exact hf i j

private theorem polynomials_units (f : ℂ → GL ι ℂ)
    (hf : Poly (fun z => (f z).val)) (hi : Poly (fun z => ((f z)⁻¹).val)) :
    coords (GL ι ℂ) ≤ polynomials f := by
  let p := fun z => ((f z).val, ((f z)⁻¹).val)
  let M := Matrix ι ι ℂ
  have hp : coords (M × M) ≤ polynomials p := by
    change (coords M).map (functionPull Prod.fst) ⊔ (coords M).map (functionPull Prod.snd) ≤ _
    apply sup_le
    · rintro _ ⟨g,hg,rfl⟩
      exact polynomials_matrix _ hf hg
    · rintro _ ⟨g,hg,rfl⟩
      exact polynomials_matrix _ hi hg
  rintro _ ⟨g,hg,rfl⟩
  exact hp hg

private theorem nat_eventually {X : Type} [Preaffine X] (f : ℂ → X)
    (hf : coords X ≤ polynomials f) (z : ℂ) {s : Set X}
    (ho : ZOpen s) (hz : f z ∈ s) : ∀ᶠ n : ℕ in cofinite, f n ∈ s := by
  change TopologicalSpace.GenerateOpen
    (Set.range (fun g : coords X => {x | g.val x ≠ 0})) s at ho
  induction ho with
  | basic s h =>
    obtain ⟨g,rfl⟩ := h
    obtain ⟨p,hp⟩ := hf g.property
    change g.val (f z) ≠ 0 at hz
    rw [hp] at hz
    have hn : p ≠ 0 := fun h => hz (by rw [h,eval_zero])
    have he := (finite_setOf_isRoot hn).preimage (Nat.cast_injective (R := ℂ)).injOn
    filter_upwards [he.eventually_cofinite_notMem] with n hen
    rw [hp]
    exact hen
  | univ => exact Eventually.of_forall fun _ => Set.mem_univ _
  | inter s t _ _ hs ht => exact (hs hz.1).and (ht hz.2)
  | sUnion S _ ih =>
    obtain ⟨a,ha,ha'⟩ := Set.mem_sUnion.mp hz
    exact (ih a ha ha').mono fun _ h => Set.mem_sUnion.mpr ⟨a,ha,h⟩

theorem specialize_nat {G : Subgroup (GL ι ℂ)} (hg : ZClosed (SetLike.coe G))
    (f : ℂ → GL ι ℂ) (hf : Poly (fun z => (f z).val))
    (hi : Poly (fun z => ((f z)⁻¹).val)) (hm : ∀ n : ℕ, f n ∈ G)
    (z : ℂ) : f z ∈ G := by
  by_contra hz
  have h : ZOpen (SetLike.coe G)ᶜ := by
    letI := zariski (GL ι ℂ)
    have hc : IsClosed (SetLike.coe G) := hg
    exact hc.isOpen_compl
  obtain ⟨n, hn⟩ := (nat_eventually f (polynomials_units f hf hi) z h hz).exists
  exact hn (hm n)


omit [DecidableEq ι] in
theorem poly_mul {U V : ℂ → Matrix ι ι ℂ} (hu : Poly U) (hv : Poly V) :
    Poly (fun z => U z * V z) := by
  choose p hp using hu
  choose q hq using hv
  intro i j
  refine ⟨∑ l, p i l * q l j, fun z => ?_⟩
  simp only [Matrix.mul_apply, eval_finset_sum, eval_mul, hp, hq]

omit [Fintype ι] [DecidableEq ι] in
theorem poly_const (A : Matrix ι ι ℂ) : Poly (fun _ => A) := by
  exact fun i j => ⟨C (A i j), fun _ => by rw [eval_C]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem poly_ext {U V : ℂ → Matrix ι ι ℂ} (hu : Poly U) (hv : Poly V)
    (he : ∀ n : ℕ, U n = V n) : U = V := by
  funext z
  refine Matrix.ext fun i j => ?_
  obtain ⟨p,hp⟩ := hu i j
  obtain ⟨q,hq⟩ := hv i j
  have heq : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨n,rfl⟩
    change p.eval (n:ℂ) = q.eval (n:ℂ)
    rw [← hp, ← hq, he n]
  rw [hp, hq, heq]

theorem poly_inverse {U V : ℂ → Matrix ι ι ℂ} (hu : Poly U) (hv : Poly V)
    (h : ∀ n : ℕ, U n * V n = 1) (z : ℂ) : U z * V z = 1 :=
  congrFun (poly_ext (poly_mul hu hv) (poly_const 1) h) z

theorem right_nat {F : Frame} {U V : ℂ → Matrix F.ι F.ι ℂ} (hu : Poly U) (hv : Poly V)
    (h : ∀ n : ℕ, U n * V n = 1) (h' : ∀ n : ℕ, V n * U n = 1)
    (hm : ∀ n : ℕ, Right F.B F.X.group (U n)) (z : ℂ) :
    Right F.B F.X.group (U z) := by
  let c : ℂ → GL F.ι ℂ := fun t =>
    ⟨U t, V t, poly_inverse hu hv h t, poly_inverse hv hu h' t⟩
  let b := F.X.P⁻¹
  let v := fun t => b * c t * b⁻¹
  have hw : Poly (fun t => (v t).val) :=
    poly_mul (poly_mul (poly_const b.val) hu) (poly_const (b⁻¹).val)
  have hw' : Poly (fun t => ((v t)⁻¹).val) := by
    simp only [v, _root_.mul_inv_rev, inv_inv, Units.val_mul]
    exact poly_mul (poly_const b.val) (poly_mul hv (poly_const (b⁻¹).val))
  have ev (t : ℂ) : (v t).val * F.B = F.B * U t := by
    change (b * c t * b⁻¹ * b).val = (b * c t).val
    rw [inv_mul_cancel_right]
  refine ⟨v z, specialize_nat F.X.zClosed_group v hw hw' ?_ z, ev z⟩
  intro n
  obtain ⟨a, ha, ea⟩ := hm n
  have he : v n = a := Units.ext (F.orbit.unit.mul_left_inj.mp ((ev n).trans ea.symm))
  rwa [he]

theorem right_pow {F : Frame} {Y : Matrix F.ι F.ι ℂ}
    (hY : Right F.B F.X.group Y) (n : ℕ) : Right F.B F.X.group (Y^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨1, F.X.group.one_mem, by rw [Units.val_one,Matrix.one_mul,Matrix.mul_one]⟩
  | succ n ih =>
    rw [pow_succ]
    exact right_mul ih hY

/-- Interpolate a unipotent right motion and its inverse. Every parameter
still gives an invertible motion in the group. -/
theorem right_path {F : Frame} {Y : Matrix F.ι F.ι ℂ} (hu : IsUnit Y)
    (hm : Right F.B F.X.group Y) (hn : IsNilpotent (Y - 1)) :
    ∃ U V : ℂ → Matrix F.ι F.ι ℂ, Poly U ∧ Poly V ∧
      (∀ m : ℕ, U m = Y^m) ∧ (∀ m : ℕ, V m = (Y⁻¹)^m) ∧
      (∀ z, U z * V z = 1) ∧ (∀ z, V z * U z = 1) ∧
      ∀ z, Right F.B F.X.group (U z) := by
  obtain ⟨U,hU,hU'⟩ := poly_powers hn
  obtain ⟨V,hV,hV'⟩ := poly_powers (nilpotent_inv hu hn)
  have h₁ := Y.mul_nonsing_inv (Y.isUnit_iff_isUnit_det.mp hu)
  have h₂ := Y.nonsing_inv_mul (Y.isUnit_iff_isUnit_det.mp hu)
  have hc : Commute Y Y⁻¹ := h₁.trans h₂.symm
  have hUV (n : ℕ) : U n * V n = 1 := by
    rw [hU',hV',← hc.mul_pow,h₁,one_pow]
  have hVU (n : ℕ) : V n * U n = 1 := by
    rw [hU',hV',← hc.symm.mul_pow,h₂,one_pow]
  exact ⟨U,V,hU,hV,hU',hV',poly_inverse hU hV hUV,poly_inverse hV hU hVU,
    right_nat hU hV hUV hVU (fun n => by rw [hU']; exact right_pow hm n)⟩

#print axioms right_path
end NumericalBridge.Projectors
