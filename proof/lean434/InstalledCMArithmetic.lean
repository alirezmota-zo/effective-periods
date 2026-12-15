import InstalledTheta
import OAI.NumberTheory.Transcendence.Arith.Geometry.Count
import OAI.NumberTheory.Transcendence.Exponential.Siegel.BasisBounds
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Observable
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Rational
import OAI.NumberTheory.Transcendence.Geo.An.Algebraize
import OAI.NumberTheory.Transcendence.Geo.An.CutOut
import OAI.NumberTheory.Transcendence.Geo.Theta.Arithmetic
import OAI.NumberTheory.Transcendence.Geo.Theta.Spread
import OAI.NumberTheory.Transcendence.MixedTate.AV.HomProof

theorem OAI.NumberTheory.Transcendence.Arith.GonLaws.periodProof.{«u»} :
    OAI.NumberTheory.Transcendence.Arith.GonLaws.{«u»} :=
  @OAI.NumberTheory.Transcendence.Arith.GonLaws.assemblyStep.{«u»}

theorem OAI.NumberTheory.Transcendence.Exponential.Siegel.BasisBounds.periodProof.{«u»} :
    OAI.NumberTheory.Transcendence.Exponential.Siegel.BasisBounds.{«u»} :=
  @OAI.NumberTheory.Transcendence.Exponential.Siegel.BasisBounds.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.Arith.GonLaws.periodProof.{«u»})

theorem OAI.NumberTheory.Transcendence.Exponential.Siegel.SliceThetaUniform.periodProof :
    OAI.NumberTheory.Transcendence.Exponential.Siegel.SliceThetaUniform :=
  @OAI.NumberTheory.Transcendence.Exponential.Siegel.SliceThetaUniform.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Siegel.BasisBounds.periodProof.{0})

theorem OAI.NumberTheory.Transcendence.Exponential.Siegel.FullThetaUniform.periodProof :
    OAI.NumberTheory.Transcendence.Exponential.Siegel.FullThetaUniform :=
  @OAI.NumberTheory.Transcendence.Exponential.Siegel.FullThetaUniform.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Siegel.SliceThetaUniform.periodProof)

theorem OAI.NumberTheory.Transcendence.Theta.LiftRatio.periodProof :
    OAI.NumberTheory.Transcendence.Theta.LiftRatio :=
  @OAI.NumberTheory.Transcendence.Theta.LiftRatio.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.SmoothChow.periodProof)
    (@OAI.NumberTheory.Transcendence.Analytic.ParamSmooth.periodProof)
    (@OAI.NumberTheory.Transcendence.Analytic.PropagateConnected.periodProof)
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.periodProof)
    (@OAI.NumberTheory.Transcendence.Exponential.Siegel.FullThetaUniform.periodProof)

theorem OAI.NumberTheory.Transcendence.Analytic.AlgebraizeEmbedding.periodProof :
    OAI.NumberTheory.Transcendence.Analytic.AlgebraizeEmbedding :=
  @OAI.NumberTheory.Transcendence.Analytic.AlgebraizeEmbedding.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.SmoothChow.periodProof)
    (@OAI.NumberTheory.Transcendence.Analytic.ParamSmooth.periodProof)

theorem OAI.NumberTheory.Transcendence.Analytic.AlgebraizeMap.periodProof :
    OAI.NumberTheory.Transcendence.Analytic.AlgebraizeMap :=
  @OAI.NumberTheory.Transcendence.Analytic.AlgebraizeMap.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.AlgebraizeEmbedding.periodProof)

theorem OAI.NumberTheory.Transcendence.AGp.HomTheory.periodProof :
    OAI.NumberTheory.Transcendence.AGp.HomTheory :=
  @OAI.NumberTheory.Transcendence.AGp.HomTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.periodProof)
    (@OAI.NumberTheory.Transcendence.Analytic.AlgebraizeMap.periodProof)

theorem OAI.NumberTheory.Transcendence.Exponential.Siegel.CMArithmetic.periodProof :
    OAI.NumberTheory.Transcendence.Exponential.Siegel.CMArithmetic :=
  @OAI.NumberTheory.Transcendence.Theta.assemblyStepCMArithmetic
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.periodProof)
    (@OAI.NumberTheory.Transcendence.Theta.LiftRatio.periodProof)
    (@OAI.NumberTheory.Transcendence.AGp.HomTheory.periodProof)

#print axioms OAI.NumberTheory.Transcendence.Exponential.Siegel.CMArithmetic.periodProof
