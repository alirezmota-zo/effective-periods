import CountableData

/-! # From individual comparisons to all the numerical consequences -/
noncomputable section
namespace NumericalBridge.Geometry.Schedule
open PeriodFactor.Numbers Frame FrameTower OddReflection Matrix Projectors
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 340000
variable {p : RSys.Pred qbar HT} {H : Geometry p} (S : Schedule H)

def R := S.list.realize

theorem included (c : Cell) (hc : c ∈ Set.range S.B) :
    ∃ l : S.R.C.seq.tower.Place c.sys,
      Matches c (S.R.L (S.R.C.a l.n)) l.e := by
  obtain ⟨n,rfl⟩ := hc
  exact ⟨S.R.loc n, S.R.align n⟩

def model {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℕ} {B : Matrix ι ι ℂ}
    (b : Graded p w B) (h : H.toCell b ∈ Set.range S.B) :
    ColumnModel S.R.C w B := by
  let c := H.toCell b
  let e := S.included c h
  let l := e.choose
  refine ⟨b.X,c.stage.generic,b.comparison,l,?_⟩
  intro t
  let Z := S.R.L (S.R.C.a l.n)
  let E : Matrix Z.ι ι ℂ := column (S := c.sys) (L := Z.sys) l.e
  have hv : Z.sys.B * E = E * B := by
    rw [← b.comparison]
    exact l.ok.comm
  have ht : (Z.X.T (t,1)).val * E = E * (b.X.T (t,1)).val := e.choose_spec t
  change (Z.X.T (t,1)).val * (Z.sys.B * E) =
    (Z.sys.B * E) * diagonal (fun j => (t:ℂ)^w j)
  rw [hv,← Matrix.mul_assoc,ht,Matrix.mul_assoc,b.action,Matrix.mul_assoc]

theorem mixed (r : Solution (data S.R.L)) :
    ObservedMixed (S.R.cover.inv.system r).blocks S.R.C.seq.tower.base := by
  classical
  intro big n J _ x hx
  let e := Fintype.equivFin J
  let t : Test := ⟨big,n,Fintype.card J,fun i => x (e.symm i),fun i => hx _⟩
  let W := H.requests t
  let M := S.model W.frame (S.rows t)
  refine ⟨W.ι, W.fin, W.dec,W.N,W.w,fun i => W.o (e i),fun i => W.j (e i),
    W.shape,W.below,fun i => W.start _,fun i => W.finish _,?_,
    fun i => W.inside _,⟨(M.mark.install r).observe _⟩⟩
  intro i
  have he := W.value (e i)
  change W.N _ _ = (x (e.symm (e i)):ℂ) at he
  rw [e.symm_apply_apply] at he
  exact he

def comparisons (r : Solution (data S.R.L)) :
    NumericalComparisons (S.R.cover.inv.system r).blocks where
  dir := S.R.C.seq.tower.dir
  label := S.R.C.seq.tower.label
  section_dir _ := rfl
  base := S.R.C.seq.tower.base
  geometry := (S.R.cover.inv.system r).geometry
  cm := S.R.cover.inv.cm r S.R.cover.types
  mixed := S.mixed r
  logarithm := ((S.model H.two S.two).mark.install r).observe _
  linked := ((S.model H.linked S.linked).mark.install r).observe _

end NumericalBridge.Geometry.Schedule

namespace NumericalBridge
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups

theorem Geometry.assemble {p : RSys.Pred qbar HT} (H : Geometry p) :
    HasNumericalComparisons := by
  obtain ⟨S⟩ := H.enumerate
  obtain ⟨r⟩ := (data S.R.L).solve
  exact ⟨_,_,⟨S.comparisons r⟩⟩

theorem Geometry.target {p : RSys.Pred qbar HT} (H : Geometry p) : Target :=
  target_of_finite_comparisons H.assemble
end NumericalBridge
#print axioms NumericalBridge.Geometry.assemble
#print axioms NumericalBridge.Geometry.target
