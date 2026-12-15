import PeriodFactor.HodgeWords

/-!
# Recovering the full group from the graded quotient

A finite filtration by additive layers on which one weight element has
nontrivial scalar action suffices. We work with groups of points. The image
of each layer map need only be closed under scalar multiplication.
-/
namespace PeriodFactor.Numbers.HodgeWords
variable {G : Type*} [Group G]

/-- One additive layer of a filtration. Values of f off U play no role. -/
structure Layer (w : G) (U V : Subgroup G) where
  E : Type
  [add : AddCommGroup E]
  [modE : Module k E]
  f : G → E
  c : k
  ne : c ≠ 1
  mul : ∀ {x y}, x ∈ U → y ∈ U → f (x*y) = f x + f y
  zero : ∀ {x}, x ∈ U → f x = 0 → x ∈ V
  scale : ∀ {x}, x ∈ U → ∀ a : k, ∃ y ∈ U, f y = a • f x
  stable : ∀ {x}, x ∈ U → w * x * w⁻¹ ∈ U
  weight : ∀ {x}, x ∈ U → f (w * x * w⁻¹) = c • f x

attribute [instance] Layer.add Layer.modE

inductive Layers (w : G) : Subgroup G → Prop where
  | nil : Layers w ⊥
  | cons {U V} (step : Layer w U V) (rest : Layers w V) : Layers w U

variable {w : G} {U V N : Subgroup G}

private theorem Layer.neg (L : Layer w U V) {x : G} (hx : x ∈ U) :
    L.f x⁻¹ = -L.f x := by
  have h := L.mul (U.one_mem) (U.one_mem)
  rw [one_mul] at h
  have h' : L.f 1 = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
  apply eq_neg_of_add_eq_zero_left
  rw [← L.mul (U.inv_mem hx) hx, inv_mul_cancel, h']

theorem Layer.lift (L : Layer w U V) (hN : N.Normal) (hw : w ∈ N) (hV : V ≤ N) :
    U ≤ N := by
  intro x hx
  obtain ⟨y, hy, ey⟩ := L.scale hx (L.c - 1)⁻¹
  let z := w * y * w⁻¹ * y⁻¹
  have hz : z ∈ U := U.mul_mem (L.stable hy) (U.inv_mem hy)
  have nz : z ∈ N := by
    dsimp [z]
    rw [mul_assoc w y, mul_assoc]
    exact N.mul_mem hw (hN.conj_mem _ (N.inv_mem hw) _)
  have hsm : L.c • L.f y - L.f y = (L.c - 1) • L.f y := by rw [sub_smul, one_smul]
  have ez : L.f z = L.f x := by
    dsimp [z]
    rw [L.mul (L.stable hy) (U.inv_mem hy), L.weight hy, L.neg hy,
      ← sub_eq_add_neg, hsm, ey, smul_inv_smul₀ (sub_ne_zero.mpr L.ne)]
  have e : x * z⁻¹ ∈ V := by
    apply L.zero (U.mul_mem hx (U.inv_mem hz))
    rw [L.mul hx (U.inv_mem hz), L.neg hz, ez, add_neg_cancel]
  simpa using N.mul_mem (hV e) nz

theorem Layers.le (L : Layers w U) (hN : N.Normal) (hw : w ∈ N) : U ≤ N := by
  induction L with
  | nil => exact bot_le
  | cons step _ ih => exact step.lift hN hw ih

theorem normal_letters {S : Set G} (hs : ∀ x ∈ S, ∀ g : G, g * x * g⁻¹ ∈ S) :
    (Subgroup.closure S).Normal := by
  constructor
  intro x hx g
  induction hx using Subgroup.closure_induction with
  | mem x h => exact Subgroup.subset_closure (hs x h g)
  | one => simp
  | mul x y _ _ hx hy =>
    have h := (Subgroup.closure S).mul_mem hx hy
    simpa only [mul_assoc, inv_mul_cancel_left] using h
  | inv x _ hx =>
    have h := (Subgroup.closure S).inv_mem hx
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using h

/-- To check generation, one may check it on the graded quotient and
exhibit a filtration for the lifts of a single element of that quotient. -/
theorem generates_of_layers {S : Set G} (hs : ∀ x ∈ S, ∀ g : G, g*x*g⁻¹ ∈ S)
    (pure : ∀ x : G, ∃ y ∈ Subgroup.closure S, y⁻¹ * x ∈ U)
    (weight : ∃ t : G, ∀ w, w⁻¹ * t ∈ U → Layers w U) :
    Subgroup.closure S = ⊤ := by
  obtain ⟨t, ht⟩ := weight
  obtain ⟨w, hw, hwt⟩ := pure t
  have hU := (ht w hwt).le (normal_letters hs) hw
  apply top_unique
  intro x _
  obtain ⟨y, hy, hyx⟩ := pure x
  simpa using (Subgroup.closure S).mul_mem hy (hU hyx)

end PeriodFactor.Numbers.HodgeWords
