import SurfaceConcordance.GenericFamilies
import SurfaceConcordance.GeometricCircles
import SurfaceConcordance.FamilyParity
import SurfaceConcordance.FamilyParityInput
import SurfaceConcordance.FamilyLift
import SurfaceConcordance.ChartConnectivity

noncomputable section
namespace SurfaceConcordance.Geometric
open scoped Manifold ContDiff
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    {f g : C(S,X)} [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [CompactSpace S] [T2Space S] [T2Space X] [PathConnectedSpace E]

def qLift (A : Track f g) (p : C(E,X)) (v : E) (hp : IsCoveringMap (p : E → X))
    (F : C(S,E)) (hf : (p : E → X) ∘ F = f) (fi : Function.Injective f)
    (gi : Function.Injective g) (reg : Generic A) : ObstructionVector (pointedSubgroup p v) := by
  let L := A.liftFrom p hp F hf
  letI := covered_hausdorff hp
  letI := different_lc A L fi gi reg
  exact SpatialCount.qGeneric p v A.map L (A.liftFrom_projects p hp F hf) hp

theorem qLift_family
    (T : I → Track f g) (reg : GenericFamily T) (p : C(E,X)) (v : E) (hp : IsCoveringMap (p : E → X))
    (F : C(S,E)) (hf : (p : E → X) ∘ F = f) (fi : Function.Injective f) (gi : Function.Injective g) :
    qLift (T 0) p v hp F hf fi gi reg.2.1 = qLift (T 1) p v hp F hf fi gi reg.2.2.1 := by
  let a := totalMap T reg
  let L := Track.familyLift p hp F hf T reg.1.continuous
  have hL (w) : p (L w) = (a w).1 := Track.familyLift_projects p hp F hf T reg.1.continuous w
  letI := chart_locallyPathConnected (M:=X) (𝓡 4)
  letI := covered_hausdorff hp
  letI : LocallyConnectedSpace (SpatialCount.Different (FamilyLocus.slice a 0) (FamilyLocus.slice L 0)) :=
    different_lc (T 0) _ fi gi reg.2.1
  letI : LocallyConnectedSpace (SpatialCount.Different (FamilyLocus.slice a 1) (FamilyLocus.slice L 1)) :=
    different_lc (T 1) _ fi gi reg.2.2.1
  exact FamilyParity.qGeneric_eq FamilyParity.surfaceFundamentalClass p v hp a L hL (surface T reg fi gi L)
    (fun D k => component_circle (T 0) p v (FamilyLocus.slice L 0) (fun w => hL (0,w)) hp fi gi reg.2.1 D k)
    (fun D k => component_circle (T 1) p v (FamilyLocus.slice L 1) (fun w => hL (1,w)) hp fi gi reg.2.2.1 D k)

end SurfaceConcordance.Geometric
