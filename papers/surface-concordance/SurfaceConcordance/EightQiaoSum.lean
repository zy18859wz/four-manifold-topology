import SurfaceConcordance.EightQiaoFinite

/-! The two signed sums at the same ordered preimages. One uses product
double cosets. The other uses the X label and the integer winding of the
same circuit, in the image subgroup fixed by the initial base path. -/
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Geometric Raised Filter Topology Manifold Set
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
  [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
  [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
  {f g : C(S,X)} (F : Track (flat f) (flat g))
  (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
  (s : S) {x : X} (b : Path x (f s))

def lifted := productLift (angle F) (initialPathLift (spatial F) s b)

theorem lifted_proj (u) :
    productProjection (coverFor s b).projection (lifted F s b u) = (F.map u).1 :=
  Prod.ext (initialPathLift_projects (spatial F) s b u) (angle_lifts F u)

theorem lifted_onto : Function.Surjective (FundamentalGroup.map (Qiao.bottom (lifted F s b)) s) := by
  let K := coverFor s b
  let _ := chart_locallyPathConnected (M:=S) (𝓡 2)
  let _ := chart_pathConnected (M:=S) (𝓡 2)
  have e : Qiao.bottom (lifted F s b) = (zeroReal K.Total).comp (K.preferred f s b) := by
    ext z
    · exact (spatial F).liftFrom_start K.projection K.covering (K.preferred f s b)
        (K.preferred_spec f s b).2.1 z
    · exact angle_zero F z
  rw [e]
  exact bottom_surjective _ s (K.preferred_spec f s b).2.2

def orderedLabel :=
  let K := coverFor s b
  SpatialCount.mapLabel (productProjection K.projection) (K.point,0)
    F.map (lifted F s b) (lifted_proj F s b)

def orderedIndex :=
  let K := coverFor s b
  index K.projection K.point ∘ orderedLabel F s b

theorem index_swap (r : OrderedDouble F.map) :
    orderedIndex F s b r.swap = SignedTarget.reverse _ (orderedIndex F s b r) := by
  let K := coverFor s b
  have e : orderedLabel F s b r.swap = reverseLabel _ (orderedLabel F s b r) :=
    fiberPairLabel_swap (productProjection K.projection) (K.point,0)
      (SpatialCount.spatialEq _ F.map _ (lifted_proj F s b) r)
  change index K.projection K.point (orderedLabel F s b r.swap) = _
  rw [e,index_reverse]; rfl

def point : UnorderedDouble F.map →
    SignedTarget.Target (pointedSubgroup (coverFor s b).projection (coverFor s b).point) :=
  Quotient.lift (fun r => sign F o w r • SignedTarget.basisClass _ (orderedIndex F s b r)) (by
    intro q r
    rintro (rfl|rfl)
    · rfl
    · rw [sign_swap,index_swap,SignedTarget.signed_reverse])

def mu [Finite (UnorderedDouble F.map)] : SignedTarget.Target (surfaceImage f s b) :=
  letI := Fintype.ofFinite (UnorderedDouble F.map)
  (coverFor s b).signedEquiv (∑ u, point F o w s b u)

variable [PathConnectedSpace (S × I)] (ν : Path ((coverFor s b).point,(0:ℝ)) (lifted F s b (s,0)))

def unsplit [Finite (UnorderedDouble F.map)] :=
  let K := coverFor s b
  Qiao.mu F.map (sign F o w) (productProjection K.projection) (K.point,0) (lifted F s b)
    (lifted_proj F s b) (s,0) ν

theorem comparison_point (u : UnorderedDouble F.map) :
    let K := coverFor s b
    iso K.projection K.point (summand F.map (sign F o w) (productProjection K.projection)
      (K.point,0) (lifted F s b) (lifted_proj F s b) (s,0) ν u) = point F o w s b u := by
  dsimp only
  rw [summand_eq,map_zsmul,iso_basis]
  exact congrArg (point F o w s b) (Quotient.out_eq u)

def targetIso :=
  let K := coverFor s b
  (iso K.projection K.point).trans K.signedEquiv

/-- Full product comparison at every integer winding for every choice of
sheet access upstairs. The track need not preserve time. -/
theorem comparison_mu [Finite (UnorderedDouble F.map)] :
    targetIso s b (unsplit F o w s b ν) = mu F o w s b := by
  letI := Fintype.ofFinite (UnorderedDouble F.map)
  unfold targetIso unsplit Qiao.mu mu
  simp only [AddEquiv.trans_apply]
  apply congrArg (coverFor s b).signedEquiv
  rw [map_sum]
  exact Finset.sum_congr rfl fun u _ => comparison_point F o w s b ν u

theorem zero_iff [Finite (UnorderedDouble F.map)] :
    unsplit F o w s b ν = 0 ↔ mu F o w s b = 0 := by
  rw [← comparison_mu F o w s b ν,map_eq_zero_iff _ (targetIso s b).injective]

end SurfaceConcordance.Qiao.Full
