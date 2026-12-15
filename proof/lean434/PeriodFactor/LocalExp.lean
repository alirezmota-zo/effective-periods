import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Exponentiation without a uniform nilpotence bound

The ambient derivation can have arbitrarily long nonzero orbits. Each vector
belongs to the kernel of a power, which supports a genuinely nilpotent operator.
For products we intertwine multiplication with the sum of the two tensor
operators on the kernels. No finite-dimensionality is required.
-/
namespace PeriodFactor.LocalExp
open Finset TensorProduct
open scoped Nat
noncomputable section

variable {V M : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup M] [Module ℚ M]

def Dies (D : Module.End ℚ V) (v : V) : Prop := ∃ n : ℕ, (D ^ n) v = 0

open scoped Classical in
def value (D : Module.End ℚ V) (v : V) : V :=
  if h : Dies D v then
    ∑ i ∈ range h.choose, (i.factorial : ℚ)⁻¹ • (D ^ i) v
  else 0

variable {D : Module.End ℚ V} {v w : V}

theorem killed_later {n m : ℕ} (hn : (D ^ n) v = 0) (hm : n ≤ m) :
    (D ^ m) v = 0 := by
  rw [← pow_sub_mul_pow D hm, Module.End.mul_apply, hn, map_zero]

theorem value_eq {n : ℕ} (h : (D ^ n) v = 0) :
    value D v = ∑ i ∈ range n, (i.factorial : ℚ)⁻¹ • (D ^ i) v := by
  have hd : Dies D v := ⟨n,h⟩
  rw [value,dif_pos hd]
  have aux {i j : ℕ} (hi : (D ^ i) v = 0) (hij : i ≤ j) :
      ∑ a ∈ range i, (a.factorial : ℚ)⁻¹ • (D ^ a) v =
        ∑ a ∈ range j, (a.factorial : ℚ)⁻¹ • (D ^ a) v := by
    refine sum_subset (range_mono hij) fun a _ hn => ?_
    rw [killed_later hi (Nat.le_of_not_lt fun hh => hn (mem_range.mpr hh)),smul_zero]
  exact (le_total hd.choose n).elim (aux hd.choose_spec) fun he => (aux h he).symm

theorem fixed (h : D v = 0) : value D v = v := by
  rw [value_eq (n := 1) (by simpa using h)]
  simp

theorem order_two (h : D (D v) = 0) : value D v = v + D v := by
  rw [value_eq (n := 2) (by simpa [pow_two] using h),sum_range_succ]
  simp

theorem Dies.add (hv : Dies D v) (hw : Dies D w) : Dies D (v+w) := by
  obtain ⟨n,hn⟩ := hv
  obtain ⟨m,hm⟩ := hw
  exact ⟨max n m,by rw [map_add,killed_later hn (le_max_left _ _),
    killed_later hm (le_max_right _ _),add_zero]⟩

theorem value_add (hv : Dies D v) (hw : Dies D w) :
    value D (v+w) = value D v + value D w := by
  obtain ⟨n,hn⟩ := hv
  obtain ⟨m,hm⟩ := hw
  have h := killed_later hn (le_max_left n m)
  have h' := killed_later hm (le_max_right n m)
  rw [value_eq (n := max n m) (by rw [map_add,h,h',add_zero]),value_eq h,value_eq h']
  simp only [map_add,smul_add,sum_add_distrib]

theorem Dies.neg_op (h : Dies D v) : Dies (-D) v := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by rw [neg_pow,Module.End.mul_apply,hn,map_zero]⟩

/-- Intertwining a nilpotent operator with an arbitrary one. -/
theorem from_nil {N : Module.End ℚ M} (j : M →ₗ[ℚ] V) (hN : IsNilpotent N)
    (hj : D.comp j = j.comp N) (x : M) :
    Dies D (j x) ∧ value D (j x) = j (IsNilpotent.exp N x) := by
  obtain ⟨n,hn⟩ := hN
  have h (i : ℕ) : (D ^ i) (j x) = j ((N ^ i) x) :=
    LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hj i) x
  have hk : (D ^ n) (j x) = 0 := by rw [h,hn,LinearMap.zero_apply,map_zero]
  refine ⟨⟨n,hk⟩,?_⟩
  rw [value_eq hk,IsNilpotent.exp_eq_sum hn]
  simp [h,LinearMap.sum_apply]

def kernel (D : Module.End ℚ V) (n : ℕ) := LinearMap.ker (D ^ n)

theorem stable (D : Module.End ℚ V) (n : ℕ) : ∀ x ∈ kernel D n, D x ∈ kernel D n := by
  intro x hx
  change (D ^ n) x = 0 at hx
  change (D ^ n) (D x) = 0
  rw [← Module.End.mul_apply,← pow_succ,pow_succ',Module.End.mul_apply,hx,map_zero]

def onKernel (D : Module.End ℚ V) (n : ℕ) : Module.End ℚ (kernel D n) :=
  D.restrict (stable D n)

theorem onKernel_nil (D : Module.End ℚ V) (n : ℕ) :
    IsNilpotent (onKernel D n) := by
  refine ⟨n,?_⟩
  rw [onKernel,Module.End.pow_restrict]
  exact LinearMap.ext fun x => Subtype.ext (show (D ^ n) x.val = 0 from x.property)

/-- Cancellation is local to the orbit of the input. -/
theorem reverse (h : Dies D v) : value (-D) (value D v) = v := by
  obtain ⟨n,hn⟩ := h
  let N := onKernel D n
  let i := (kernel D n).subtype
  let x : kernel D n := ⟨v,hn⟩
  have hN : IsNilpotent N := onKernel_nil D n
  have hi : D.comp i = i.comp N := rfl
  have hi' : (-D).comp i = i.comp (-N) := rfl
  change value (-D) (value D (i x)) = i x
  rw [(from_nil i hN hi x).2,(from_nil i hN.neg hi' _).2,
    ← Module.End.mul_apply,IsNilpotent.exp_neg_mul_exp_self hN,Module.End.one_apply]

variable {A : Type*} [CommRing A] [Algebra ℚ A] {d : Module.End ℚ A}

def Leibniz (d : Module.End ℚ A) : Prop :=
  ∀ a b : A, d (a*b) = a * d b + d a * b

theorem Leibniz.neg (h : Leibniz d) : Leibniz (-d) := by
  intro a b
  simp only [LinearMap.neg_apply,h a b,mul_neg,neg_mul,neg_add]

theorem pair {U W : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup W] [Module ℚ W]
    {N : Module.End ℚ U} {M : Module.End ℚ W} (h : Leibniz d)
    (i : U →ₗ[ℚ] A) (j : W →ₗ[ℚ] A)
    (hN : IsNilpotent N) (hM : IsNilpotent M)
    (hi : d.comp i = i.comp N) (hj : d.comp j = j.comp M) (x : U) (y : W) :
    Dies d (i x * j y) ∧ value d (i x * j y) = value d (i x) * value d (j y) := by
  let X : Module.End ℚ (U ⊗[ℚ] W) := N.rTensor _
  let Y : Module.End ℚ (U ⊗[ℚ] W) := M.lTensor _
  have hX : IsNilpotent X := hN.map (Module.End.rTensorAlgHom ℚ (U) (W))
  have hY : IsNilpotent Y := hM.map (Module.End.lTensorAlgHom ℚ (W) (U))
  have hc : Commute X Y := by ext; simp [X,Y]
  let mul : (U ⊗[ℚ] W) →ₗ[ℚ] A :=
    (LinearMap.mul' ℚ A).comp (TensorProduct.map i j)
  have hmul : d.comp mul = mul.comp (X + Y) := by
    ext u v
    change d (mul (u ⊗ₜ[ℚ] v)) = mul ((X+Y) (u ⊗ₜ[ℚ] v))
    simp only [LinearMap.comp_apply,mul,TensorProduct.map_tmul,LinearMap.mul'_apply,
      LinearMap.add_apply,X,Y,LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,map_add]
    have hu : d (i u) = i (N u) := LinearMap.congr_fun hi u
    have hv : d (j v) = j (M v) := LinearMap.congr_fun hj v
    rw [h _ _,hu,hv,add_comm]
  have h1 := from_nil mul (hc.isNilpotent_add hX hY) hmul (x ⊗ₜ[ℚ] y)
  have h2 := (from_nil (D := d) i hN hi x).2
  have h3 := (from_nil (D := d) j hM hj y).2
  have heX : IsNilpotent.exp X = (IsNilpotent.exp N).rTensor (W) :=
    (hN.map_exp (Module.End.rTensorAlgHom ℚ (U) (W))).symm
  have heY : IsNilpotent.exp Y = (IsNilpotent.exp M).lTensor (U) :=
    (hM.map_exp (Module.End.lTensorAlgHom ℚ (W) (U))).symm
  simpa only [mul,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.mul'_apply,
    IsNilpotent.exp_add_of_commute hc hX hY,heX,heY,Module.End.mul_apply,
    LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,h2,h3] using h1

/-- Exponentiation on a pair of finite orbits respects their product. -/
theorem product (h : Leibniz d) {a b : A} (ha : Dies d a) (hb : Dies d b) :
    Dies d (a*b) ∧ value d (a*b) = value d a * value d b := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨m,hm⟩ := hb
  let N := onKernel d n
  let M := onKernel d m
  let i := (kernel d n).subtype
  let j := (kernel d m).subtype
  let x : kernel d n := ⟨a,hn⟩
  let y : kernel d m := ⟨b,hm⟩
  have hN : IsNilpotent N := onKernel_nil d n
  have hM : IsNilpotent M := onKernel_nil d m
  exact pair h i j hN hM rfl rfl x y

def hom (h : Leibniz d) (hd : ∀ a, Dies d a) : A →+* A where
  toFun := value d
  map_one' := fixed (by simpa using (h 1 1).symm)
  map_zero' := fixed (map_zero d)
  map_add' a b := value_add (hd a) (hd b)
  map_mul' a b := (product h (hd a) (hd b)).2

end
end PeriodFactor.LocalExp
