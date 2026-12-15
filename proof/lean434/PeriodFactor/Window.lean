import PeriodFactor.RightCurve
import PeriodFactor.SpanRank
import PeriodFactor.Numbers

/-! # Descending matrix directions on finite samples of numerical periods -/
noncomputable section
namespace PeriodFactor.Numbers.Window
open RightDescent MvPolynomial FiniteMotion
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

abbrev Dual := ℂ →ₗ[k] k
abbrev Row := List (P × ℂ)

def read (l : Dual) (r : Row) : P := (r.map fun p => l p.2 • p.1).sum

theorem read_mem (U : Submodule k P) (l : Dual) (hl : l 1 = 0)
    (r : Row) (h : ∀ p ∈ r, p.1 ∈ U ∨ ∃ c : k, p.2 = (c : ℂ)) :
    read l r ∈ U := by
  apply U.list_sum_mem
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  rcases h p hp with hx | ⟨c,he⟩
  · exact U.smul_mem _ hx
  rw [he, show (c : ℂ) = c • (1 : ℂ) from (Algebra.algebraMap_eq_smul_one c),
    map_smul,hl,smul_zero,zero_smul]
  exact U.zero_mem

theorem read_finite (r : Row) :
    ∃ t : Finset ℂ, ∀ l : Dual, (∀ b ∈ t, l b = 0) → read l r = 0 := by
  classical
  refine ⟨(r.map Prod.snd).toFinset,fun l hl => ?_⟩
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  rw [hl _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)),zero_smul]

structure Block where
  ix : Type
  [fin : Fintype ix]
  [dec : DecidableEq ix]
  B : Matrix ix ix ℂ
  Z : Matrix ix ix ℂ
  valid : ∀ (L : ℂ →ₗ[k] ℂ) (p : MvPolynomial (ix × ix) k), aeval (flat B) p = 0 →
    directional B (B * (B⁻¹ * Z * B).map L) p = 0

attribute [instance] Block.fin Block.dec
namespace Block
variable (F : Block)

def V (l : Dual) := F.B * (F.B⁻¹ * F.Z * F.B).map ((algebraMap k ℂ) ∘ l)

abbrev Pol := MvPolynomial (F.ix × F.ix) k

def value (p : F.Pol) := aeval (flat F.B) p
def variation (l : Dual) (p : F.Pol) := directional F.B (F.V l) p

theorem equal (l : Dual) {p q : F.Pol} (h : F.value p = F.value q) :
    F.variation l p = F.variation l q := by
  let L := (Algebra.linearMap k ℂ).comp l
  have e : F.variation l (p-q) = 0 :=
    F.valid L _ (by rw [map_sub]; exact sub_eq_zero.mpr h)
  have a := directional_add F.B (F.V l) (p-q) q
  rw [sub_add_cancel] at a
  exact a.trans (by rw [show directional F.B (F.V l) (p-q) = 0 from e, zero_add]; rfl)

def Fits (l : Dual) (a : P) (r : Row) : Prop :=
  ∃ p : F.Pol, F.value p = (a : ℂ) ∧ F.variation l p = (read l r : ℂ)

end Block

structure Cover where
  r : P → Row
  localFit : ∀ (l : Dual), l 1 = 0 → ∀ a b : P, ∃ F : Block,
    F.Fits l a (r a) ∧ F.Fits l b (r b) ∧
    F.Fits l (a+b) (r (a+b)) ∧ F.Fits l (a*b) (r (a*b))
  tate : ∀ p ∈ r tau, ∃ c : k, p.2 = (c : ℂ)
  J : Type
  x : J → P
  w : J → ℕ
  span : Submodule.span k (Set.range x) = ⊤
  lower : ∀ j, ∀ p ∈ r (x j),
    p.1 ∈ Submodule.span k (x '' {i | w i < w j}) ∨ ∃ c : k, p.2 = (c : ℂ)

namespace Cover
variable (A : Cover) (l : Dual)

def D (a : P) := read l (A.r a)

theorem laws (hl : l 1 = 0) (a b : P) :
    A.D l (a+b) = A.D l a + A.D l b ∧
    A.D l (a*b) = a * A.D l b + A.D l a * b := by
  obtain ⟨F,⟨p,hp,dp⟩,⟨q,hq,dq⟩,⟨u,hu,du⟩,v,hv,dv⟩ := A.localFit l hl a b
  have he : F.variation l u = F.variation l (p+q) := F.equal l (by
    rw [hu,Block.value,map_add,← Block.value,← Block.value,hp,hq]; rfl)
  have hf : F.variation l v = F.variation l (p*q) := F.equal l (by
    rw [hv,Block.value,map_mul,← Block.value,← Block.value,hp,hq]; rfl)
  constructor
  · apply Subtype.ext
    change (read l (A.r (a+b)) : ℂ) = (read l (A.r a) : ℂ) + (read l (A.r b) : ℂ)
    rw [← du,he,← dp,← dq]
    exact directional_add _ _ _ _
  · apply Subtype.ext
    change (read l (A.r (a*b)) : ℂ) =
      (a : ℂ) * (read l (A.r b) : ℂ) + (read l (A.r a) : ℂ) * (b : ℂ)
    rw [← dv,hf,← dp,← dq,← hp,← hq]
    exact directional_mul _ _ _ _

theorem scalar (hl : l 1 = 0) (c : k) : A.D l (algebraMap k P c) = 0 := by
  obtain ⟨F,⟨p,hp,dp⟩,_⟩ := A.localFit l hl (algebraMap k P c) 0
  apply Subtype.ext
  change (read l (A.r (algebraMap k P c)) : ℂ) = 0
  rw [← dp,F.equal l (q := C c) (by rw [hp,Block.value,aeval_C]; rfl)]
  exact directional_C _ _ _


def op (hl : l 1 = 0) : Module.End k P where
  toFun := A.D l
  map_add' a b := (A.laws l hl a b).1
  map_smul' c a := by
    change A.D l (c • a) = c • A.D l a
    rw [Algebra.smul_def,Algebra.smul_def,(A.laws l hl _ _).2,A.scalar l hl,zero_mul,add_zero]

theorem strict :
    ∃ r : P → ℕ, ∀ l : Dual, l 1 = 0 → ∀ a, A.D l a ≠ 0 → r (A.D l a) < r a := by
  obtain ⟨r,hr⟩ := Moving.span_rank A.x A.w A.span
  refine ⟨r,fun l hl => hr (A.op l hl) ?_⟩
  intro j
  exact read_mem _ _ hl _ (A.lower j)

theorem fixed (hl : l 1 = 0) : A.D l tau = 0 :=
  (show read l (A.r tau) ∈ (⊥ : Submodule k P) from
    read_mem _ _ hl _ (fun p hp => Or.inr (A.tate p hp)))

end Cover
end PeriodFactor.Numbers.Window
