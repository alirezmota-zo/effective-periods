import OAI.NumberTheory.Transcendence.Geo.An.Chow
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.ParamSmooth
import OAI.NumberTheory.Transcendence.Geo.An.Propagation
import OAI.NumberTheory.Transcendence.Geo.Theta.Marking
import OAI.NumberTheory.Transcendence.Geo.Theta.Realize
import OAI.NumberTheory.Transcendence.MixedTate.AV.XConnectivity
import OAI.NumberTheory.Transcendence.MixedTate.AV.XExponential

theorem OAI.NumberTheory.Transcendence.Analytic.Connectivity.periodProof :
    OAI.NumberTheory.Transcendence.Analytic.Connectivity :=
  @OAI.NumberTheory.Transcendence.Analytic.Connectivity.assemblyStep

theorem OAI.NumberTheory.Transcendence.AGp.FibreConnectivity.periodProof :
    OAI.NumberTheory.Transcendence.AGp.FibreConnectivity :=
  @OAI.NumberTheory.Transcendence.AGp.FibreConnectivity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.Connectivity.periodProof)

theorem OAI.NumberTheory.Transcendence.AGp.ExpTheory.periodProof :
    OAI.NumberTheory.Transcendence.AGp.ExpTheory :=
  @OAI.NumberTheory.Transcendence.AGp.ExpTheory.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.FibreConnectivity.periodProof)

theorem OAI.NumberTheory.Transcendence.Analytic.SmoothChow.periodProof :
    OAI.NumberTheory.Transcendence.Analytic.SmoothChow :=
  @OAI.NumberTheory.Transcendence.Analytic.SmoothChow.assemblyStep

theorem OAI.NumberTheory.Transcendence.Analytic.ParamSmooth.periodProof :
    OAI.NumberTheory.Transcendence.Analytic.ParamSmooth :=
  @OAI.NumberTheory.Transcendence.Analytic.ParamSmooth.assemblyStep

theorem OAI.NumberTheory.Transcendence.Analytic.PropagateConnected.periodProof :
    OAI.NumberTheory.Transcendence.Analytic.PropagateConnected :=
  @OAI.NumberTheory.Transcendence.Analytic.PropagateConnected.assemblyStep

theorem OAI.NumberTheory.Transcendence.Theta.RealizePoints.periodProof :
    OAI.NumberTheory.Transcendence.Theta.RealizePoints :=
  @OAI.NumberTheory.Transcendence.Theta.RealizePoints.assemblyStep
    (@OAI.NumberTheory.Transcendence.AGp.ExpTheory.periodProof)
    (@OAI.NumberTheory.Transcendence.Analytic.SmoothChow.periodProof)
    (@OAI.NumberTheory.Transcendence.Analytic.ParamSmooth.periodProof)
    (@OAI.NumberTheory.Transcendence.Analytic.PropagateConnected.periodProof)

theorem OAI.NumberTheory.Transcendence.Theta.Algebraize.periodProof :
    OAI.NumberTheory.Transcendence.Theta.Algebraize :=
  @OAI.NumberTheory.Transcendence.Theta.Algebraize.assemblyStep
    (@OAI.NumberTheory.Transcendence.Theta.RealizePoints.periodProof)

#print axioms OAI.NumberTheory.Transcendence.Theta.Algebraize.periodProof
