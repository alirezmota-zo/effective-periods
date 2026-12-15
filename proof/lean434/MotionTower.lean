import FrameGroup
import CompatibleBase
import SpanSamples
import SystemScale

/-! # Compatible symmetries seen at every finite stage and summand -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion ReflectionPoint Frame
open PeriodFactor.Numbers.Galois
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 260000

namespace Frame.Includes
variable {S L : Frame} {e : S.ι ↪ L.ι}
def restrict (h : S.Includes L e) : L.Mot →* S.Mot where
  toFun := h.cut
  map_one' := by
    apply Mot.ext
    refine Matrix.ext fun i j => ?_
    change (1 : Matrix L.ι L.ι k) (e i) (e j) = (1 : Matrix S.ι S.ι k) i j
    simp [Matrix.one_apply,e.injective.eq_iff]
  map_mul' a b := Mot.ext (restrict_mul e _ _ (h.down b).2)

theorem entry (h : S.Includes L e) (m : L.Mot) (i j : S.ι) :
    (L.B * m.val.map (algebraMap k ℂ)) (e i) (e j) =
    (S.B * (h.cut m).val.map (algebraMap k ℂ)) i j := by
  simp only [Matrix.mul_apply,Matrix.map_apply]
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro l hl
    rw [(h.down m).2 l hl j,map_zero,mul_zero]
  intro l
  rw [h.inside]
  rfl
end Frame.Includes

namespace FrameTower
def motions (T : FrameTower) : PointTower (fun n => (T.sys n).Mot) where
  proj h := (T.ok h).cut
  proj_id n x := by
    apply Subtype.ext
    refine Matrix.ext fun i j => ?_
    change x.val (T.embed (le_refl n) i) (T.embed (le_refl n) j) = x.val i j
    rw [T.ident,T.ident]
  proj_comp h t x := by
    apply Subtype.ext
    refine Matrix.ext fun i j => ?_
    change x.val (T.embed (h.trans t) i) (T.embed (h.trans t) j) =
      x.val (T.embed t (T.embed h i)) (T.embed t (T.embed h j))
    rw [T.comp h t i,T.comp h t j]
  surj n := (T.ok (Nat.le_succ n)).surj

variable (T : FrameTower)
def identity : T.motions.Limit := ⟨fun _ => 1,fun _ _ h => (T.ok h).restrict.map_one⟩
def Index := Γ × T.motions.Limit
def dir (γ : Γ) : T.Index := (γ,T.identity)
def label (i : T.Index) : Γ := i.1
def base : T.Index := T.dir inclusion

structure Place (F : Frame) where
  n : ℕ
  e : F.ι ↪ (T.sys n).ι
  ok : F.Includes (T.sys n) e

variable {T} {F : Frame}

def Place.read (l : T.Place F) (u : T.motions.Limit) : F.Mot := l.ok.cut (u.val l.n)
def Place.point (l : T.Place F) (p : T.bases.Limit) : F.Base := l.ok.cutBase (p.val l.n)

theorem Place.onto (l : T.Place F) : Function.Surjective l.read := by
  intro x
  obtain ⟨q,rfl⟩ := l.ok.surj x
  obtain ⟨u,hu⟩ := T.motions.eval_surjective l.n q
  exact ⟨u,congrArg l.ok.cut hu⟩

theorem Place.read_identity (l : T.Place F) : l.read T.identity = 1 :=
  l.ok.restrict.map_one

theorem Place.lifts (l : T.Place F) (q : T.Index → Matrix F.ι F.ι k)
    (h : ∀ u : T.motions.Limit, q (inclusion,u) = (l.read u).val) :
    Lifts F.B F.X.group q := by
  intro r hr he
  obtain ⟨u,hu⟩ := l.onto ⟨r,hr,he⟩
  exact ⟨(inclusion,u),(h u).trans (congrArg Subtype.val hu)⟩

end FrameTower
end NumericalBridge
#print axioms NumericalBridge.FrameTower.Place.lifts
