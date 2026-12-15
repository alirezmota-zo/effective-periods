import BlockOrbit
import PairedSpectrum

/-! # Characters from a linear span of products -/
noncomputable section
namespace PeriodFactor.Numbers.Block
open FiniteMotion Matrix
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 220000

variable {I : Type} (B : Block I) (e : B.Index)
def read (M : Matrix B.ι B.ι ℂ) := flat (M * B.B.map P.val) e

theorem read_add (U V : Matrix B.ι B.ι ℂ) :
    B.read e (U+V) = B.read e U + B.read e V := by
  rw [read,add_mul]
  rfl

theorem read_smul (c : ℂ) (U : Matrix B.ι B.ι ℂ) :
    B.read e (c • U) = c * B.read e U := by
  rw [read,smul_mul_assoc]
  rfl

theorem prod_append (s t : List I) : B.product (s++t) = B.product s * B.product t := by
  simp [product]

variable {B} {e} {n : I → ℕ}
def Reads (B : Block I) (e : B.Index) (n : I → ℕ) : Prop :=
  ∀ l, B.read e (B.product l) = (2:ℂ)^(l.map n).sum * flat (B.B.map P.val) e

namespace Reads
variable (h : B.Reads e n)

include h in
theorem cyclic (hs : B.Spans) (u v) (hu : u ∈ B.G) (hv : v ∈ B.G) :
    B.read e (u.val*v.val) = B.read e (v.val*u.val) := by
  refine Submodule.span_induction (p := fun U _ =>
    B.read e (U*v.val) = B.read e (v.val*U)) ?_ ?_ ?_ ?_ (hs u hu)
  · rintro _ ⟨s,rfl⟩
    refine Submodule.span_induction (p := fun V _ =>
      B.read e (B.product s*V) = B.read e (V*B.product s)) ?_ ?_ ?_ ?_ (hs v hv)
    · rintro _ ⟨t,rfl⟩
      rw [← prod_append,← prod_append,h _,h _,List.map_append,List.map_append,
        List.sum_append,List.sum_append,add_comm]
    · simp
    · intro a b _ _ ha hb
      rw [mul_add,add_mul,read_add,read_add,ha,hb]
    · intro c a _ ha
      rw [mul_smul_comm,smul_mul_assoc,read_smul,read_smul,ha]
  · simp
  · intro a b _ _ ha hb
    rw [add_mul,mul_add,read_add,read_add,ha,hb]
  · intro c a _ ha
    rw [smul_mul_assoc,mul_smul_comm,read_smul,read_smul,ha]

include h in
theorem right (hs : B.Spans) (i : I) (u) (hu : u ∈ B.G) :
    B.read e (u.val*(B.g i).val) = (2:ℂ)^n i * B.read e u.val := by
  refine Submodule.span_induction (p := fun U _ =>
    B.read e (U*(B.g i).val) = (2:ℂ)^n i * B.read e U) ?_ ?_ ?_ ?_ (hs u hu)
  · rintro _ ⟨s,rfl⟩
    rw [show (B.g i).val = B.product [i] by simp [product],
      ← prod_append,h _,h _,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,pow_add]
    ring
  · simp [read,flat]
  · intro a b _ _ ha hb
    rw [add_mul,read_add,read_add,ha,hb,mul_add]
  · intro c a _ ha
    rw [smul_mul_assoc,read_smul,read_smul,ha,mul_left_comm]

include h in
theorem conjugate (hs : B.Spans) (i : I) (u)
    (hc : ∃ y ∈ B.G, u = y * B.g i * y⁻¹) (g) (hg : g ∈ B.G) :
    B.read e (g*u).val = (2:ℂ)^n i * B.read e g.val := by
  obtain ⟨y,hy,rfl⟩ := hc
  have step (a b) (ha : a ∈ B.G) (hb : b ∈ B.G) :
      B.read e (a*b).val = B.read e (b*a).val := h.cyclic hs a b ha hb
  have hgy := B.G.mul_mem hg hy
  have inv := B.G.inv_mem hy
  rw [← mul_assoc,← mul_assoc,step _ _ (B.G.mul_mem hgy (B.mem i)) inv,← mul_assoc]
  rw [Units.val_mul,h.right hs i _ (B.G.mul_mem inv hgy),step _ _ inv hgy,
    mul_assoc,mul_inv_cancel,mul_one]

end Reads
end PeriodFactor.Numbers.Block
