import PeriodFactor.WordDensity
import PeriodFactor.ComparisonBlock

noncomputable section
namespace PeriodFactor.Numbers.HodgeWords
open Galois
variable {I : Type} {H : I → HPath} {dir : Γ → I} {label : I → Γ}

theorem Blocks.matrix (h : Blocks H dir label) : MatrixWords H := by
  intro a b
  obtain ⟨D,p,q,rfl,rfl⟩ := h a b
  refine ⟨D.ix,D.fin,D.dec,D.B.map P.val,p,q,D.unit,
    (D.at_complex p).symm,(D.at_complex q).symm,?_⟩
  intro Q R hQ hR uQ uR
  obtain ⟨g,hg⟩ := D.ratios Q R hQ hR uQ uR
  obtain ⟨l,_,hl,_⟩ := (D.quotient p).words g
  change (l.map D.val).prod = g at hl
  refine ⟨l,?_⟩
  rw [D.act_complex,D.act_complex,hl,hg]
  exact ⟨rfl,rfl⟩

theorem Blocks.linear (h : Blocks H dir label) : LinearOrbit H := h.matrix.linear

end PeriodFactor.Numbers.HodgeWords
