import PeriodFactor.FiniteConclusion

/-!
# Effective translations from a section of a group projection

A set-theoretic section is enough for cancellation. On the generating
entries only, require a polynomial expression for transport, in the old
entries and the algebraic increments. This is where effectivity is used.
Neither inverse-translations on P nor maps P → P are part of the data.
-/
noncomputable section
namespace PeriodFactor.Numbers
open MvPolynomial
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1200000

variable {σ : Type} {y : σ → P}

structure SectionOrbit (y : σ → P) where
  G : Type
  U : Type
  [grp : Group G]
  [ugrp : Group U]
  π : G →* U
  s : U → G
  right : ∀ z, π (s z) = z
  p : G → P →ₐ[k] ℂ
  base : p 1 = P.val
  tate : ∀ g, p g tau = (tau : ℂ)
  Q : (σ → ℂ) → U
  inj : Function.Injective Q
  equivariant : ∀ g, Q (p g ∘ y) = Q (P.val ∘ y) * π g

attribute [instance] SectionOrbit.grp SectionOrbit.ugrp

namespace SectionOrbit

variable (S : SectionOrbit y)

def inc (u : σ → k) : σ → ℂ := fun i => algebraMap k ℂ (u i)

def move (g : S.G) (u : σ → k) : S.G :=
  g * (S.s (S.Q (S.p g ∘ y)))⁻¹ * S.s (S.Q (S.p g ∘ y + inc u))

theorem move_coord (g : S.G) (u : σ → k) :
    S.p (S.move g u) ∘ y = S.p g ∘ y + inc u := by
  apply S.inj
  rw [S.equivariant,move,map_mul,map_mul,map_inv,S.right,S.right,
    ← mul_assoc,← mul_assoc,← S.equivariant,mul_inv_cancel,one_mul]

theorem undo (g : S.G) (u : σ → k) : S.move (S.move g u) (-u) = g := by
  have hn : inc (-u) = -inc u := by funext i; simp [inc]
  rw [move,S.move_coord,hn,← sub_eq_add_neg,add_sub_cancel_right]
  unfold move
  rw [mul_assoc _ _ (S.s _ )⁻¹,mul_inv_cancel,mul_one,inv_mul_cancel_right]

/-- Uniform polynomial formulas on entries, with no division allowed. -/
def EntryTest (S : SectionOrbit y) : Prop :=
  ∃ (ι : Type) (b : ι → P), Algebra.adjoin k (Set.range b) = ⊤ ∧
    ∀ i, ∃ r : MvPolynomial (ι ⊕ σ) k, ∀ g u,
      S.p (S.move g u) (b i) = aeval (Sum.elim (S.p g ∘ b) (inc u)) r

def expr (a : P) : Prop :=
  ∃ r : MvPolynomial σ P, ∀ (g : S.G) (u : σ → k),
    S.p g (eval (fun i => algebraMap k P (u i)) r) = S.p (S.move g u) a

private theorem subst (g : S.G) (u : σ → k) {ι : Type} (b : ι → P)
    (r : MvPolynomial (ι ⊕ σ) k) :
    S.p g (eval (fun i => algebraMap k P (u i))
      (aeval (Sum.elim (C ∘ b) X) r)) = aeval (Sum.elim (S.p g ∘ b) (inc u)) r := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,aeval_C]
    change S.p g (eval _ (C (algebraMap k P c))) = _
    rw [eval_C,AlgHom.commutes]
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | mul_X r i hr =>
    rw [map_mul,map_mul,map_mul,map_mul,hr,aeval_X,aeval_X]
    cases i with
    | inl j => simp
    | inr j => simp [inc]

theorem formulas (h : S.EntryTest) : ∀ a : P, S.expr a := by
  obtain ⟨ι,b,hb,H⟩ := h
  intro a
  have ha : a ∈ Algebra.adjoin k (Set.range b) := by rw [hb]; exact Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨r,hr⟩ := H i
    exact ⟨aeval (Sum.elim (C ∘ b) X) r,fun g u =>
      (S.subst g u b r).trans (hr g u).symm⟩
  | algebraMap c =>
    exact ⟨C (algebraMap k P c),fun _ _ => by rw [eval_C,AlgHom.commutes,AlgHom.commutes]⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p+q,fun g u => by rw [map_add,map_add,map_add,hp,hq]⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p*q,fun g u => by rw [map_mul,map_mul,map_mul,hp,hq]⟩


variable (h : S.EntryTest)

def value (u : σ → k) (a : P) : P :=
  eval (fun i => algebraMap k P (u i)) (S.formulas h a).choose

theorem character (u : σ → k) (a : P) (g : S.G) :
    S.p g (S.value h u a) = S.p (S.move g u) a :=
  (S.formulas h a).choose_spec g u

theorem at_base (u : σ → k) (a : P) : P.val (S.value h u a) = S.p (S.move 1 u) a :=
  S.base ▸ S.character h u a 1

private theorem injP {a b : P} (e : P.val a = P.val b) : a = b := Subtype.ext e

def endo (u : σ → k) : P →ₐ[k] P where
  toFun := S.value h u
  map_one' := injP (by rw [at_base,map_one,map_one])
  map_zero' := injP (by rw [at_base,map_zero,map_zero])
  map_add' a b := injP (by rw [at_base,map_add,map_add,at_base,at_base])
  map_mul' a b := injP (by rw [at_base,map_mul,map_mul,at_base,at_base])
  commutes' c := injP (by rw [at_base,AlgHom.commutes,AlgHom.commutes])

def shifts : PointShifts y where
  f := S.endo h
  fixed u := by
    apply injP
    change P.val (S.value h u tau) = _
    rw [at_base,S.tate]
    rfl
  shift u i := by
    apply injP
    change P.val (S.value h u (y i)) = _
    rw [at_base,map_add,AlgHom.commutes]
    have e := congrFun (S.move_coord 1 u) i
    rw [S.base] at e
    exact e
  cancel u a := by
    apply injP
    change P.val (S.value h (-u) (S.value h u a)) = _
    rw [at_base,character]
    have e := S.undo 1 (-u)
    rw [neg_neg] at e
    rw [e,S.base]
  poly a := ⟨(S.formulas h a).choose,fun _ => rfl⟩

def family {B : Subalgebra k ℂ} (e : (P.val.comp (present k tau y)).range = B) :
    PointFamily B σ := ⟨y,S.shifts h,e⟩

end SectionOrbit

theorem target_of_sections {J I ρ : Type} [Nonempty J] {A : J → Subalgebra k ℂ}
    {F : FiniteHodge A I} (C : FiniteComparison F) {z : ρ → P}
    (S : SectionOrbit y) (T : SectionOrbit z) (hs : S.EntryTest) (ht : T.EntryTest)
    (es : (P.val.comp (present k tau y)).range = zetaLog)
    (et : (P.val.comp (present k tau z)).range = iterated)
    (n : Named y) : Target :=
  target_of_finite_points C (S.family hs es) (T.family ht et) n

end PeriodFactor.Numbers
