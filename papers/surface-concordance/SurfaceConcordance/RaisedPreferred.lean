import SurfaceConcordance.RaisedChartIdentity

/-! Transport the integral target as well as the obstruction vector
to the ambient group based by the given initial access path. -/
noncomputable section
namespace SurfaceConcordance
namespace SubgroupCover
variable {X : Type*} [TopologicalSpace X] {x : X} {H : Subgroup (FundamentalGroup X x)}
    (C : SubgroupCover x H)

def signedEquiv :
    SignedTarget.Target (pointedSubgroup C.projection C.point) ≃+ SignedTarget.Target H := by
  rcases C with @⟨E,top,pc,p,hp,w,hw,im⟩
  subst x
  have e : FundamentalGroup.mapOfEq p (rfl : p w = p w) = FundamentalGroup.map p w := by
    ext a
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [e] at im
  change SignedTarget.Target (pointedSubgroup p w) ≃+ SignedTarget.Target H
  rw [← im]

theorem signedEquiv_iota (u : ObstructionVector (pointedSubgroup C.projection C.point)) :
    C.signedEquiv (SignedTarget.iota _ u) = SignedTarget.iota H (C.vectorEquiv u) := by
  rcases C with @⟨E,top,pc,p,hp,w,hw,im⟩
  subst x
  have e : FundamentalGroup.mapOfEq p (rfl : p w = p w) = FundamentalGroup.map p w := by
    ext a
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  have same : H = pointedSubgroup p w := by rw [e] at im; exact im.symm
  subst same
  rfl
end SubgroupCover
end SurfaceConcordance

namespace SurfaceConcordance.Geometric
open Set Topology Raised CircleCount
open scoped Manifold ContDiff
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [CompactSpace S] [T2Space S] [T2Space X] [ConnectedSpace X] [ConnectedSpace S] {f g : C(S,X)}
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    (A : Track f g) (base : S) {x : X} (accessPath : Path x (f base))
    (fi : Function.Injective f) (gi : Function.Injective g) (reg : Generic A)
    (h : C(S × I,ℝ)) (s : Raised.Small h)

def initialPathLift : C(S × I,(coverFor base accessPath).Total) := by
  let C := coverFor base accessPath
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  exact A.liftFrom C.projection C.covering (C.preferred f base accessPath)
    (C.preferred_spec f base accessPath).2.1

theorem initialPathLift_projects (z : S × I) :
    (coverFor base accessPath).projection (initialPathLift A base accessPath z) = (A.map z).1 := by
  let C := coverFor base accessPath
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  exact A.liftFrom_projects C.projection C.covering (C.preferred f base accessPath)
    (C.preferred_spec f base accessPath).2.1 z

def preferredSpatialLabel :=
  SpatialCount.mapLabel (coverFor base accessPath).projection (coverFor base accessPath).point
    A.map (initialPathLift A base accessPath) (initialPathLift_projects A base accessPath)

def preferredCircleSum [Finite (UnorderedDouble (Raised.map A.map h))] :
    SignedTarget.Target (surfaceImage f base accessPath) :=
  let C := coverFor base accessPath
  C.signedEquiv (circleSignedSum o w A.map h s C.projection C.point
    (initialPathLift A base accessPath) (initialPathLift_projects A base accessPath))

/-- The equality in precisely the initial path's image-subgroup coordinates.
The hypotheses on the oriented circuits are explicit geometric obligations. -/
theorem height_preferred_in_charts
    (imm : Manifold.IsImmersion (cyl 2) raisedTrackModel ∞ (Raised.map A.map h))
    (transverse : ∀ q, HeightSigns.frameVolume (doubleMatrix o w A.map h q) ≠ 0)
    (smooth : ∀ q, delta A.map h q = 0 →
      ContDiffAt ℝ 1 (differenceAt o w A.map h q) (pairCoordinates o A.map q q))
    (invertible : ∀ q, delta A.map h q = 0 → ∃ e : PairCoord ≃L[ℝ] (Fin 6 → ℝ),
      HasFDerivAt (differenceAt o w A.map h q) (e : PairCoord →L[ℝ] (Fin 6 → ℝ))
        (pairCoordinates o A.map q q))
    (adapt : ∀ K : ConnectedComponents (UnorderedDouble A.map),
      (∃ u : UnorderedDouble (Raised.map A.map h), (unordered A.map h u).val ∈ componentSet K) →
      (∀ q ∈ orderedOver K, reverseLabel _ (preferredSpatialLabel A base accessPath q) ≠
        preferredSpatialLabel A base accessPath q) →
      AdaptedCircuit o w A.map h K) :
    ∃ fin : Finite (UnorderedDouble (Raised.map A.map h)),
      letI := fin
      preferredCircleSum o w A base accessPath h s =
        SignedTarget.iota _ (q A base accessPath fi gi reg) := by
  let C := coverFor base accessPath
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  obtain ⟨fin,he⟩ := height_identity_in_charts o w A C.projection C.point C.covering
    (C.preferred f base accessPath) (C.preferred_spec f base accessPath).2.1
    fi gi reg h s imm transverse smooth invertible adapt
  exact ⟨fin,(congrArg C.signedEquiv he).trans (C.signedEquiv_iota _)⟩
end SurfaceConcordance.Geometric
