import InstalledCMArithmetic
import OAI.NumberTheory.Transcendence.MixedTate.AV.AppellProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.Atiyah
import OAI.NumberTheory.Transcendence.MixedTate.AV.RDeligneProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.RTheory
import OAI.NumberTheory.Transcendence.MixedTate.AV.UVEProof

theorem OAI.NumberTheory.Transcendence.AGp.AppellTheory.periodProof :
    OAI.NumberTheory.Transcendence.AGp.AppellTheory :=
  @OAI.NumberTheory.Transcendence.AGp.AppellTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.periodProof)

theorem OAI.NumberTheory.Transcendence.AGp.AtiyahTheory.periodProof :
    OAI.NumberTheory.Transcendence.AGp.AtiyahTheory :=
  @OAI.NumberTheory.Transcendence.AGp.AtiyahTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.periodProof)
    (@OAI.NumberTheory.Transcendence.AGp.AppellTheory.periodProof)

theorem OAI.NumberTheory.Transcendence.AGp.AVUVETheory.periodProof :
    OAI.NumberTheory.Transcendence.AGp.AVUVETheory :=
  @OAI.NumberTheory.Transcendence.AGp.AVUVETheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.AtiyahTheory.periodProof)
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.periodProof)
    (@OAI.NumberTheory.Transcendence.Analytic.AlgebraizeMap.periodProof)

theorem OAI.NumberTheory.Transcendence.UVETheory.periodProof :
    OAI.NumberTheory.Transcendence.UVETheory :=
  @OAI.NumberTheory.Transcendence.UVETheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.periodProof)
    (@OAI.NumberTheory.Transcendence.AGp.AVUVETheory.periodProof)

theorem OAI.NumberTheory.Transcendence.Groups.DeligneForOne.periodProof :
    OAI.NumberTheory.Transcendence.Groups.DeligneForOne :=
  @OAI.NumberTheory.Transcendence.Groups.DeligneForOne.assemblyStep

theorem OAI.NumberTheory.Transcendence.RealizationTheory.periodProof :
    OAI.NumberTheory.Transcendence.RealizationTheory :=
  @OAI.NumberTheory.Transcendence.RealizationTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.periodProof)
    (@OAI.NumberTheory.Transcendence.UVETheory.periodProof)
    (@OAI.NumberTheory.Transcendence.Groups.DeligneForOne.periodProof)

#print axioms OAI.NumberTheory.Transcendence.RealizationTheory.periodProof
