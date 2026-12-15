import OAI.NumberTheory.Transcendence.Geo.Analytic.RungeVanishing
import OAI.NumberTheory.Transcendence.Geo.Log.ComparisonProof
import OAI.NumberTheory.Transcendence.Geo.Log.DivisorProof
import OAI.NumberTheory.Transcendence.Geo.Log.EvalProof
import OAI.NumberTheory.Transcendence.Geo.Log.OpenProof
import OAI.NumberTheory.Transcendence.Geo.QC.GAGAProof
import OAI.NumberTheory.Transcendence.Geo.QC.Projective

theorem OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.periodProof :
    OAI.NumberTheory.Transcendence.LogSch.DivisorFacts :=
  @OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.assemblyStep

theorem OAI.NumberTheory.Transcendence.QC.CohFinite.periodProof.{«u»} :
    OAI.NumberTheory.Transcendence.QC.CohFinite.{«u»} :=
  @OAI.NumberTheory.Transcendence.QC.CohFinite.assemblyStep.{«u»}

theorem OAI.NumberTheory.Transcendence.LogFam.EvalFacts.periodProof :
    OAI.NumberTheory.Transcendence.LogFam.EvalFacts :=
  @OAI.NumberTheory.Transcendence.LogFam.EvalFacts.assemblyStep
    (@OAI.NumberTheory.Transcendence.QC.CohFinite.periodProof.{0})

theorem OAI.NumberTheory.Transcendence.Analytic.RungeVanishing.periodProof :
    OAI.NumberTheory.Transcendence.Analytic.RungeVanishing :=
  @OAI.NumberTheory.Transcendence.Analytic.RungeVanishing.assemblyStep

theorem OAI.NumberTheory.Transcendence.QC.GAGA.periodProof :
    OAI.NumberTheory.Transcendence.QC.GAGA :=
  @OAI.NumberTheory.Transcendence.QC.GAGA.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.RungeVanishing.periodProof)

theorem OAI.NumberTheory.Transcendence.Geo.LogOpenComparison.periodProof :
    OAI.NumberTheory.Transcendence.Geo.LogOpenComparison :=
  @OAI.NumberTheory.Transcendence.Geo.LogOpenComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.periodProof)

theorem OAI.NumberTheory.Transcendence.Geo.LogComparison.periodProof :
    OAI.NumberTheory.Transcendence.Geo.LogComparison :=
  @OAI.NumberTheory.Transcendence.Geo.LogComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.periodProof)
    (@OAI.NumberTheory.Transcendence.LogFam.EvalFacts.periodProof)
    (@OAI.NumberTheory.Transcendence.QC.GAGA.periodProof)
    (@OAI.NumberTheory.Transcendence.Geo.LogOpenComparison.periodProof)

#print axioms OAI.NumberTheory.Transcendence.Geo.LogComparison.periodProof
