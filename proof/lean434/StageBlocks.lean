import ArchGeometry
import TypeMT
import ObservedTarget

/-! # A directed system of blocks and its mixed observation maps -/
noncomputable section
namespace NumericalBridge.FrameTower
open PeriodFactor.Numbers PeriodFactor.FiniteMotion ReflectionPoint Frame
open PeriodFactor.Numbers.Galois CMGeometry
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
variable {T : FrameTower}

structure System (d : T.motions.Limit) where
  eff : ∀ n, (T.sys n).Effective
  hit : ∀ x : P, ∃ n, ∃ u v : (T.sys n).ι, (T.sys n).B u v = P.val x
  main : ∀ n, ArchData (d.val n)
  J : Type
  obj : J → Frame
  loc : ∀ j, T.Place (obj j)
  aux : ∀ j, ArchData ((loc j).read d)

namespace System
variable {d : T.motions.Limit} (S : T.System d)

def act (d : T.motions.Limit) : T.Action := ⟨T.compatible_base.some,d⟩

abbrev idx (S : T.System d) := ℕ ⊕ S.J

def sys : S.idx → Frame
  | .inl n => T.sys n
  | .inr j => S.obj j

def here : ∀ j, T.Place (S.sys j)
  | .inl n => T.stage n
  | .inr j => S.loc j

def model : ∀ j, ArchData ((S.here j).read d)
  | .inl n => S.main n
  | .inr j => S.aux j

theorem effective (j : S.idx) : (S.sys j).Effective := by
  intro x y
  rw [← (S.here j).ok.inside]
  exact S.eff _ _ _

def get (j : S.idx) := (act d).realized (S.here j) (S.effective j) (S.model j)

theorem extends_stage (j : S.idx) {m : ℕ} (h : (S.here j).n ≤ m) :
    (S.get j).Extends (S.get (.inl m)) :=
  (act d).enlarges (S.here j) (S.effective j) (S.model j).diagonal.some h
    (S.effective (.inl m)) (S.main m).diagonal.some

def blocks : Blocks T.Index where
  J := S.idx
  R := S.get
  larger i j := ⟨.inl (max (S.here i).n (S.here j).n),
    S.extends_stage i (le_max_left _ _), S.extends_stage j (le_max_right _ _)⟩
  capture x := by
    obtain ⟨n,u,v,h⟩ := S.hit x
    exact ⟨.inl n,(u,v),Subtype.ext h⟩

def geometry (j : S.blocks.J) : BlockGeometry (S.blocks.R j) T.dir T.label :=
  (act d).geometry (S.here j) (S.effective j) (S.model j)

def Y (j : S.blocks.J) : RSys qbar HT (S.blocks.R j).ι := (S.model j).X

theorem cm (h : MTCover S.blocks S.Y) : CMComparisons S.blocks T.label :=
  comparisons_mt (dir := T.dir) S.Y (fun j => (S.model j).group.le)
    (fun j => (S.geometry j).same)
    (fun j => (act d).recover (S.here j) (S.model j)) h
