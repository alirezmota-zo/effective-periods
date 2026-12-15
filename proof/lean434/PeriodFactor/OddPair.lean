import PeriodFactor.SeedMotion
import PeriodFactor.MatrixOrbit

/-!
# A two-point test for a single real period of odd weight

Only the first column on the two indicated rows of the two translates
is used. The linear independence needed in the ternary argument follows
from these entries and complex conjugation.
-/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion MvPolynomial ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

structure PairBlock (t y : P) where
  ix : Type
  [fin : Fintype ix]
  [dec : DecidableEq ix]
  B : Matrix ix ix ℂ
  G : Subgroup (Matrix ix ix ℂ)ˣ
  O : MatrixOrbit k B G
  i : ix
  j : ix
  ne : i ≠ j
  rows : TwoRows B i j
  scale : B i i = (t : ℂ)
  value : B j i = (y : ℂ)
  effective : ∀ a, flat B a ∈ P

attribute [instance] PairBlock.fin PairBlock.dec

namespace PairBlock
variable {t y : P} (F : PairBlock t y)

def hits (r v : ℂ) : Prop :=
  ∃ g ∈ F.G, ((g : Matrix F.ix F.ix ℂ) * F.B) F.i F.i = r ∧
    ((g : Matrix F.ix F.ix ℂ) * F.B) F.j F.i = v

theorem carry {r v : ℂ} (h : F.hits r v) (a c d : k)
    (e : (a : ℂ) * (t : ℂ) + (c : ℂ) * (y : ℂ) + (d : ℂ) = 0) :
    (a : ℂ) * r + (c : ℂ) * v + (d : ℂ) = 0 := by
  obtain ⟨g,hg,hr,hv⟩ := h
  let p : MvPolynomial (F.ix × F.ix) k :=
    C a * X (F.i,F.i) + C c * X (F.j,F.i) + C d
  have h0 : aeval (flat F.B) p = 0 := by
    simp only [p,map_add,map_mul,aeval_C,aeval_X,flat,F.scale,F.value]
    exact e
  have e' := F.O.generic g hg p h0
  simp only [p,map_add,map_mul,aeval_C,aeval_X,flat,hr,hv] at e'
  exact e'

theorem free {r v w : ℂ} (hr : r ≠ (t : ℂ)) (hv : v ≠ w)
    (h : F.hits r v) (h' : F.hits r w) : AffineFree k (t : ℂ) (y : ℂ) := by
  intro a c d e
  change (a : ℂ) * (t : ℂ) + (c : ℂ) * (y : ℂ) + (d : ℂ) = 0 at e
  have f := F.carry h a c d e
  have g := F.carry h' a c d e
  have hc : (c : ℂ) = 0 := by
    by_contra hn
    exact hv (mul_left_cancel₀ hn (add_left_cancel (add_right_cancel (f.trans g.symm))))
  rw [hc,zero_mul,add_zero] at f e
  have ha : (a : ℂ) = 0 := by
    by_contra hn
    exact hr (mul_left_cancel₀ hn (add_right_cancel (f.trans e.symm)))
  rw [ha,zero_mul,zero_add] at e
  exact ⟨Subtype.ext ha,Subtype.ext hc,Subtype.ext e⟩

end PairBlock

def PairCover (t y : P) : Prop :=
  ∀ a b c : P, ∃ F : PairBlock t y, ∀ z ∈ ({a,b,c} : Set P),
    (z : ℂ) ∈ Algebra.adjoin k (Set.range (flat F.B))

theorem PairCover.cover {t y : P} (D : PairCover t y) : Cover P t y := by
  intro a b c
  obtain ⟨F,hF⟩ := D a b c
  exact ⟨F.ix,inferInstance,inferInstance,F.B,F.i,F.j,F.O.unit,F.ne,F.rows,
    F.scale,F.value,F.effective,hF a (by simp),hF b (by simp),hF c (by simp),F.O.ternary⟩


def ConjugatePair (t y : P) : Prop :=
  ∃ (F : PairBlock t y) (s : ℂ), s ≠ 1 ∧
    F.hits (s * (t : ℂ)) ((y : ℂ) + (s-1) * ((y : ℂ)/(t : ℂ)) * (t : ℂ)) ∧
    F.hits (s * (t : ℂ)) ((y : ℂ) + (s-1) * conj ((y : ℂ)/(t : ℂ)) * (t : ℂ))

theorem prime_of_conjugate {y : P} {n : ℕ} (hn : Odd n) (hy : (y : ℂ) ≠ 0)
    (hr : conj (y : ℂ) = (y : ℂ)) (D : PairCover (tau^n) y)
    (E : ConjugatePair (tau^n) y) : Prime y := by
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨F,s,hs,h₁,h₂⟩ := E
  have ht : ((tau^n : P) : ℂ) ≠ 0 := pow_ne_zero n tau_cne
  apply D.cover.prime
  refine F.free ?_ ?_ h₁ h₂
  · intro h
    exact hs (mul_right_cancel₀ ht (h.trans (one_mul _).symm))
  · intro h
    exact distinct_ratio hn hy hr
      (mul_left_cancel₀ (sub_ne_zero.mpr hs) (mul_right_cancel₀ ht (add_left_cancel h)))

theorem logTwo_prime_pair (D : PairCover tau logTwo) (E : ConjugatePair tau logTwo) :
    Prime logTwo := by
  have h : (logTwo : ℂ) = (Real.log 2 : ℝ) := by
    rw [coe_logTwo,Complex.ofReal_log (by norm_num),Complex.ofReal_ofNat]
  apply prime_of_conjugate (n := 1) ⟨0,rfl⟩ _ _ (by simpa using D) (by simpa using E)
  · rw [h]
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  · rw [h,Complex.conj_ofReal]

theorem zetaThree_prime_pair (D : PairCover (tau^3) zetaThree)
    (E : ConjugatePair (tau^3) zetaThree) : Prime zetaThree :=
  prime_of_conjugate ⟨1,rfl⟩ nz3 real3 D E

end PeriodFactor.Numbers
