import ReflectionPoint
import NamedReflection

/-!
# The three named responses from finite comparison orbits

Each comparison has its own complex group. The algebraic matrices for
both comparisons act through the same indexed family of endomorphisms.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Moving FiniteMotion
open NumericalBridge.OddReflection NumericalBridge.ReflectionPoint

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

structure NamedOrbit {I : Type} (F : I → P →ₐ[k] P) (base : I) : Prop where
  log : ∃ (q v : I → Matrix (Fin 2) (Fin 2) k) (G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ),
    (∀ i, q i * v i = 1) ∧ (∀ i, v i * q i = 1) ∧ q base = 1 ∧ v base = 1 ∧
    RowAction F ![1,logTwo] q v w₂ ∧ MatrixOrbit k logB G ∧ Stable G ∧
    HasSign logB G S₂ ∧ Lifts logB G q
  zeta : ∃ (q v : I → Matrix (Fin 3) (Fin 3) k) (G : Subgroup (Matrix (Fin 3) (Fin 3) ℂ)ˣ),
    (∀ i, q i * v i = 1) ∧ (∀ i, v i * q i = 1) ∧ q base = 1 ∧ v base = 1 ∧
    RowAction F ![1,zetaThree,cornerEight] q v w ∧ MatrixOrbit k zetaB G ∧ Stable G ∧
    HasSign zetaB G S ∧ Lifts zetaB G q

namespace NamedOrbit

variable {I : Type} {F : I → P →ₐ[k] P} {base : I}

theorem rows (O : NamedOrbit F base) : ReflectionRows F base := by
  constructor
  · obtain ⟨q,v,G,hq,hv,bq,bv,hr,ho,hc,hd,hl⟩ := O.log
    exact ⟨q,v,hq,hv,bq,bv,hr,log_covers ho hc hd hv hl⟩
  · obtain ⟨q,v,G,hq,hv,bq,bv,hr,ho,hc,hd,hl⟩ := O.zeta
    exact ⟨q,v,hq,hv,bq,bv,hr,zeta_covers ho hc hd hv hl⟩

theorem responses (O : NamedOrbit F base) (T : I → Grading k P)
    (hf : ∀ i a, ((T i).H a).eval 2 = F i a) :
    ThreeResponses (T base) (fun i => (T i).H) :=
  O.rows.responses T hf

end NamedOrbit
end PeriodFactor.Numbers

#check PeriodFactor.Numbers.NamedOrbit.responses
#print axioms PeriodFactor.Numbers.NamedOrbit.responses
