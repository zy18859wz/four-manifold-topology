import SurfaceConcordance.GenericInvariance
noncomputable section
namespace SurfaceConcordance
open scoped Manifold ContDiff
universe u
variable {X : Type u} [TopologicalSpace X] {x : X} {H : Subgroup (FundamentalGroup X x)}
/-- Transport the vector along the basepoint equality of this very covering.
There is no choice of an extra path or of a conjugate of the subgroup. -/
def SubgroupCover.vectorEquiv (C : SubgroupCover x H) :
    ObstructionVector (pointedSubgroup C.projection C.point) ≃+ ObstructionVector H := by
  rcases C with @⟨E,top,pc,p,hp,w,hw,im⟩
  subst x
  have e : FundamentalGroup.mapOfEq p (rfl : p w = p w) = FundamentalGroup.map p w := by
    ext a
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [e] at im
  change ObstructionVector (pointedSubgroup p w) ≃+ ObstructionVector H
  rw [← im]

namespace Geometric
variable {S : Type*} [TopologicalSpace S] {f g : C(S,X)}
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [CompactSpace S] [T2Space S] [T2Space X] [ConnectedSpace S] [ConnectedSpace X]

def coverFor (v : S) (accessPath : Path x (f v)) : SubgroupCover x (surfaceImage f v accessPath) :=
  (chart_subgroupCover (𝓡 4) x (surfaceImage f v accessPath)).some

/-- Definition 2.4 in the stated image subgroup, from the initial base path.
For a manifold with boundary this module takes X to be its spatial interior. -/
def q (A : Track f g) (v : S) (accessPath : Path x (f v)) (fi : Function.Injective f)
    (gi : Function.Injective g) (reg : Generic A) : ObstructionVector (surfaceImage f v accessPath) := by
  let C := coverFor v accessPath
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  exact C.vectorEquiv (qLift A C.projection C.point C.covering (C.preferred f v accessPath)
    (C.preferred_spec f v accessPath).2.1 fi gi reg)
end Geometric
end SurfaceConcordance
