import SurfaceConcordance.HomotopyInvariance
import SurfaceConcordance.SingleApproximation
import SurfaceConcordance.RelativeOperations
noncomputable section
namespace SurfaceConcordance.Geometric
open scoped Manifold ContDiff
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    {f g : C(S,X)} [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [PathConnectedSpace E]
    (A : Track f g) (p : C(E,X)) (v : E) (hp : IsCoveringMap (p : E → X))
    (F : C(S,E)) (hf : (p : E → X) ∘ F = f) (fi : Function.Injective f)
    (gi : Function.Injective g) (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)

/-- The value on an arbitrary continuous track is computed on an actual
generic track homotopic to it relative to both ends. -/
def continuousQLift : ObstructionVector (pointedSubgroup p v) :=
  let h := exists_generic A fi gi sf sg
  qLift h.choose p v hp F hf fi gi h.choose_spec.2

theorem continuousQLift_eq_of_representative (B : Track f g) (h : RelEnds A B) (gb : Generic B) :
    continuousQLift A p v hp F hf fi gi sf sg = qLift B p v hp F hf fi gi gb := by
  let r := exists_generic A fi gi sf sg
  exact qLift_relEnds r.choose B p v hp F hf fi gi r.choose_spec.2 gb (r.choose_spec.1.symm.trans h)

theorem continuousQLift_of_generic (ga : Generic A) :
    continuousQLift A p v hp F hf fi gi sf sg = qLift A p v hp F hf fi gi ga :=
  continuousQLift_eq_of_representative A p v hp F hf fi gi sf sg A (RelEnds.refl A) ga

theorem continuousQLift_relEnds (B : Track f g) (h : RelEnds A B) :
    continuousQLift A p v hp F hf fi gi sf sg = continuousQLift B p v hp F hf fi gi sf sg := by
  let r := exists_generic B fi gi sf sg
  exact continuousQLift_eq_of_representative A p v hp F hf fi gi sf sg r.choose (h.trans r.choose_spec.1)
    r.choose_spec.2

variable [ConnectedSpace S] [ConnectedSpace X] (base : S) {x : X} (accessPath : Path x (f base))
def continuousQ : ObstructionVector (surfaceImage f base accessPath) := by
  let C := coverFor base accessPath
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  exact C.vectorEquiv (continuousQLift A C.projection C.point C.covering (C.preferred f base accessPath)
    (C.preferred_spec f base accessPath).2.1 fi gi sf sg)

theorem continuousQ_of_generic (ga : Generic A) :
    continuousQ A fi gi sf sg base accessPath = q A base accessPath fi gi ga := by
  let C := coverFor base accessPath
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  exact congrArg C.vectorEquiv (continuousQLift_of_generic A _ C.point C.covering _ _ fi gi sf sg ga)

theorem continuousQ_relEnds (B : Track f g) (h : RelEnds A B) :
    continuousQ A fi gi sf sg base accessPath = continuousQ B fi gi sf sg base accessPath := by
  let C := coverFor base accessPath
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  exact congrArg C.vectorEquiv (continuousQLift_relEnds A _ C.point C.covering _ _ fi gi sf sg B h)
end SurfaceConcordance.Geometric
