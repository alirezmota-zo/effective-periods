module

public import SelectedAssemblies
public import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem

/-! The comparison input, in both matrix conventions, for the geometric class over qbar. -/
public section
namespace PeriodOrbit
set_option maxHeartbeats 1200000
open OAI.NumberTheory.Transcendence Groups MumfordTate Matrix
variable {n : Type} [DecidableEq n] [Fintype n]

theorem comparison {X : HSys n} (hx : HGeometric X) :
    X.ArchComparison :=
  @ArchTheorem.comparison ArchTheorem.assembled qbar le_rfl n _ _ X hx

private theorem inv_mem {G : Type} [Group G] [Preaffine G] [HasSigma G]
    [TwistMul G] [RegularInv G] {A B : G} (h : B ∈ zClosureOver qbar {A}) :
    B⁻¹ ∈ zClosureOver qbar {A⁻¹} :=
  regular_inv.mapsTo_zClosureOver (fun σ _ x => twist_inv σ x)
    (Set.mapsTo_singleton.mpr (Set.mem_singleton (A⁻¹))) h

theorem inverse_locus {X : HSys n} (hx : HGeometric X) :
    zClosureOver qbar {X.P⁻¹} = {B | B * X.P ∈ X.mt id} := by
  have hc := comparison hx
  have hg : zClosureOver qbar {X.P} = X.torsor := hc.generic
  ext B
  have hh : B ∈ zClosureOver qbar {X.P⁻¹} ↔ B⁻¹ ∈ zClosureOver qbar {X.P} := by
    constructor
    · exact fun h => by simpa only [inv_inv] using inv_mem h
    · exact fun h => by simpa only [inv_inv] using inv_mem h
  rw [hh, hg, X.mem_torsor, hc.group_eq_of_qbar rfl, Set.mem_ofPred_eq,
      ← _root_.mul_inv_rev, Subgroup.inv_mem_iff]

end PeriodOrbit
#check PeriodOrbit.comparison
#print axioms PeriodOrbit.comparison
#check PeriodOrbit.inverse_locus
#print axioms PeriodOrbit.inverse_locus
