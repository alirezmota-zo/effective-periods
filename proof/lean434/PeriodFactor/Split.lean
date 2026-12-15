import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Division

/-!
The algebraic step of the period argument. The inputs are two inverse changes of
variables over the ring of parameters. They need not be additive group actions.
No arithmetic comparison statement is postulated in this file.
-/

namespace PeriodFactor
open MvPolynomial
open scoped TensorProduct
noncomputable section

variable {A : Type*} [CommRing A] {ι : Type*}

/-- Coordinate-ring form of a family with polynomial inverse at the same parameter. -/
structure Transport (y : ι → A) where
  fwd : A →+* MvPolynomial ι A
  rev : A →+* MvPolynomial ι A
  shift (i : ι) : fwd (y i) = C (y i) + X i
  unshift (i : ι) : rev (y i) = C (y i) - X i
  cancel₁ (a : A) : eval₂Hom rev X (fwd a) = C a
  cancel₂ (a : A) : eval₂Hom fwd X (rev a) = C a

namespace Transport
variable {y : ι → A} (T : Transport y)

/-- Pull back along the map to the zero fiber. -/
def center : A →+* A := (eval y).comp T.rev

@[simp] theorem center_y (i : ι) : T.center (y i) = 0 := by
  simp [center, T.unshift]

/-- The coefficient ring inside A. -/
abbrev base : Subring A := T.center.range

def encode : A →+* MvPolynomial ι T.base :=
  (MvPolynomial.map T.center.rangeRestrict).comp T.fwd

def decode : MvPolynomial ι T.base →+* A := eval₂Hom T.base.subtype y

@[simp] theorem encode_y (i : ι) : T.encode (y i) = X i := by
  have eq0 : T.center.rangeRestrict (y i) = 0 :=
    Subtype.ext (T.center_y i)
  simp only [encode, RingHom.comp_apply, T.shift, map_add, map_C, eq0, map_zero, zero_add, map_X]

@[simp] theorem decode_X (i : ι) : T.decode (X i) = y i :=
  eval₂Hom_X' _ _ _

@[simp] theorem decode_C (r : T.base) : T.decode (C r) = (r : A) :=
  eval₂Hom_C _ _ _

theorem decode_encode (a : A) : T.decode (T.encode a) = a := by
  have h : T.decode.comp (MvPolynomial.map T.center.rangeRestrict) =
      (eval y).comp (eval₂Hom T.rev X) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, map_C, eval₂Hom_C, decode_C]
      rfl
    · intro i
      simp only [RingHom.comp_apply, map_X, eval₂Hom_X', eval_X, decode_X]
  change T.decode.comp (MvPolynomial.map T.center.rangeRestrict) (T.fwd a) = a
  rw [h, RingHom.comp_apply, T.cancel₁, eval_C]

theorem encode_center (a : A) :
    T.encode (T.center a) = C (T.center.rangeRestrict a) := by
  have h : T.encode.comp (eval y) =
      (MvPolynomial.map T.center.rangeRestrict).comp (eval₂Hom T.fwd X) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, eval_C, eval₂Hom_C]
      rfl
    · intro i
      simp only [RingHom.comp_apply, eval_X, encode_y, eval₂Hom_X', map_X]
  change T.encode.comp (eval y) (T.rev a) = _
  rw [h, RingHom.comp_apply, T.cancel₂, map_C]

@[simp] theorem encode_base (b : T.base) : T.encode (b : A) = C b := by
  obtain ⟨a, rfl⟩ := T.center.rangeRestrict_surjective b
  exact T.encode_center a

theorem encode_decode (p : MvPolynomial ι T.base) : T.encode (T.decode p) = p := by
  have h : T.encode.comp T.decode = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, decode_C, encode_base, RingHom.id_apply]
    · intro i
      simp only [RingHom.comp_apply, decode_X, encode_y, RingHom.id_apply]
  exact DFunLike.congr_fun h p

/-- A genuine polynomial-ring equivalence, for arbitrary (also infinite) index types. -/
def split : MvPolynomial ι T.base ≃+* A :=
  { T.decode with
    invFun := T.encode
    left_inv := T.encode_decode
    right_inv := T.decode_encode }

@[simp] theorem split_X (i : ι) : T.split (X i) = y i := T.decode_X i

theorem mem_base_of_fixed {a : A} (h : T.rev a = C a) : a ∈ T.base := by
  refine ⟨a, ?_⟩
  simp [center, h]

include T

theorem prime_coord [IsDomain A] (i : ι) : Prime (y i) := by
  rw [← T.split_X i, MulEquiv.prime_iff T.split]
  exact MvPolynomial.X_prime (i := i)

theorem divides_product [IsDomain A] (i : ι) {a b c : A} (h : a * b = y i * c) :
    y i ∣ a ∨ y i ∣ b :=
  (T.prime_coord i).dvd_or_dvd ⟨c, h⟩

end Transport
end
end PeriodFactor
