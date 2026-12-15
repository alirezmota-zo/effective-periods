import AssembleFrames
import FiniteOrbit

/-! # Recovering the linear orbit condition using only linear spans of matrices -/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion MvPolynomial Matrix
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
variable {I : Type}

namespace Block
variable (B : Block I)

def product (l : List I) := ((l.map B.g).prod).val

def Spans : Prop :=
  ∀ u ∈ B.G, u.val ∈ Submodule.span ℂ (Set.range B.product)

theorem transfer (hs : B.Spans) (e f : B.Index) (x y : ℂ)
    (h : ∀ l, x * flat (B.product l * B.B.map P.val) e +
      y * flat (B.product l * B.B.map P.val) f = 0) (u) (hu : u ∈ B.G) :
    x * flat (u.val * B.B.map P.val) e + y * flat (u.val * B.B.map P.val) f = 0 := by
  refine Submodule.span_induction (p := fun M _ =>
    x * flat (M * B.B.map P.val) e + y * flat (M * B.B.map P.val) f = 0)
    ?_ ?_ ?_ ?_ (hs u hu)
  · rintro _ ⟨l,rfl⟩
    exact h l
  · simp [flat]
  · intro a b _ _ ha hb
    rw [add_mul]
    simp only [flat,Matrix.add_apply] at *
    linear_combination ha + hb
  · intro c a _ ha
    rw [smul_mul_assoc]
    simp only [flat,Matrix.smul_apply,smul_eq_mul] at *
    linear_combination c * ha

theorem sample (hs : B.Spans) (e f : B.Index) (x y : ℂ)
    (h : ∀ l, x * flat (B.product l * B.B.map P.val) e +
      y * flat (B.product l * B.B.map P.val) f = 0) (hf : flat B.B f ≠ 0) :
    ∃ u v : k, v ≠ 0 ∧ x * algebraMap k ℂ u + y * algebraMap k ℂ v = 0 := by
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  have hd : aeval (flat (B.B.map P.val)) (detPoly B.ι k * X f) ≠ 0 := by
    rw [map_mul,FiniteMotion.eval_det,aeval_X]
    apply mul_ne_zero ((B.B.map P.val).isUnit_iff_isUnit_det.mp B.orbit.unit).ne_zero
    exact fun h => hf (Subtype.ext h)
  obtain ⟨a,ha,hn⟩ := exists_point _ hd
  rw [map_mul,FiniteMotion.eval_det,aeval_X] at hn
  have unit := (restore a).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hn))
  obtain ⟨g,hg,eg⟩ := B.orbit.lift (restore a) ha unit
  have t := B.transfer hs e f x y h g hg
  rw [eg] at t
  exact ⟨a e,a f,right_ne_zero_of_mul hn,t⟩
end Block

namespace Blocks
variable (A : Blocks I)

theorem product (j : A.J) (l : List I) :
    ((A.R j).B.map (act2 A.F l)).map P.val =
      (A.R j).product l * (A.R j).B.map P.val := by
  induction l using List.reverseRecOn with
  | nil => simp [Block.product]; rfl
  | append_singleton l i ih =>
    let U := A.R j
    let L := U.q i * diagonal (fun r => (2:k)^U.w r) * U.v i
    have e : U.B.map (act2 A.F (l ++ [i])) =
        U.B.map (act2 A.F l) * L.map (algebraMap k P) := by
      apply Matrix.ext
      intro a b
      change act2 A.F (l ++ [i]) (U.B a b) = _
      have hi : A.F i (U.B a b) = (U.B * L.map (algebraMap k P)) a b :=
        A.entry i j (a,b)
      rw [show act2 A.F (l ++ [i]) (U.B a b) =
        act2 A.F l (A.F i (U.B a b)) from by simp [act2,List.foldr_append],hi]
      simp only [Matrix.mul_apply,Matrix.map_apply,← act2Hom_apply,map_sum,map_mul,
        AlgHom.commutes]
    have hs : (U.B * L.map (algebraMap k P)).map P.val = (U.g i).val * U.B.map P.val :=
      U.agree i
    rw [Matrix.map_mul] at hs
    change (U.B.map (act2 A.F (l ++ [i]))).map P.val = _
    rw [e,Matrix.map_mul,ih,Matrix.mul_assoc,hs,← Matrix.mul_assoc]
    simp [Block.product,U]

private theorem via_scalar (a b : P) (x y : ℂ) (h : x * (a:ℂ) + y * (b:ℂ) = 0)
    (h' : b ≠ 0 → ∃ u v : k, v ≠ 0 ∧ x * algebraMap k ℂ u + y * algebraMap k ℂ v = 0) :
    x * genericPoint a + y * genericPoint b = 0 := by
  by_cases hb : b = 0
  · subst b
    simp only [Subalgebra.coe_zero,mul_zero,add_zero,mul_eq_zero] at h
    rcases h with rfl|ha
    · simp
    · rw [show a = 0 from Subtype.ext ha]
      simp
  obtain ⟨u,v,hv,he⟩ := h' hb
  have hn : algebraMap k ℂ v ≠ 0 := (map_ne_zero _).mpr hv
  by_cases hx : x = 0
  · rw [hx,zero_mul,zero_add] at he
    rw [hx,(mul_eq_zero.mp he).resolve_right hn]
    simp
  have e : algebraMap k P v * a = algebraMap k P u * b := by
    apply Subtype.ext
    change algebraMap k ℂ v * (a:ℂ) = algebraMap k ℂ u * (b:ℂ)
    apply mul_left_cancel₀ hx
    linear_combination algebraMap k ℂ v * h - (b:ℂ) * he
  have eq := congrArg genericPoint e
  rw [map_mul,map_mul,AlgHom.commutes,AlgHom.commutes] at eq
  apply mul_left_cancel₀ hn
  linear_combination x * eq + genericPoint b * he

theorem orbit (sp : ∀ j, (A.R j).Spans) (a b : P) (x y : ℂ)
    (h : ∀ l, x * (act2 A.F l a : ℂ) + y * (act2 A.F l b : ℂ) = 0) :
    x * genericPoint a + y * genericPoint b = 0 := by
  apply via_scalar _ _ _ _ (h [])
  intro hb
  obtain ⟨n,r,rfl⟩ := A.capture a
  obtain ⟨m,s,rfl⟩ := A.capture b
  obtain ⟨j,hn,hm⟩ := A.larger n m
  obtain ⟨e,he,_⟩ := hn r
  obtain ⟨f,hf,_⟩ := hm s
  rw [he,hf] at h
  rw [hf] at hb
  refine (A.R j).sample (sp j) e f x y ?_ hb
  intro l
  rw [← A.product]
  exact h l
end Blocks
end PeriodFactor.Numbers
#print axioms PeriodFactor.Numbers.Blocks.orbit
