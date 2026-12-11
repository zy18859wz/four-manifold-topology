import SurfaceConcordance.CellPreferred

/-! Theorem 6.1. The spatial manifold may have boundary. Only the
surface and the marked ambient basepoint need lie in its interior. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Topology Set SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 800000
variable {W S HW : Type*} [TopologicalSpace W] [TopologicalSpace S] [TopologicalSpace HW]
  (J : ModelWithCorners ℝ (Euc 4) HW) [ChartedSpace HW W] [IsManifold J ∞ W]
  [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
  [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S]
  [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
  {f g : C(S,space J W)} {v : S} {w : W} (hw : w ∈ J.interior W) {b : Path w (f v).val}
  (C : SubgroupCover w (surfaceImage ((inclusion J W).comp f) v b))

abbrev InteriorOrientation (W : Type*) [TopologicalSpace W] [ChartedSpace HW W] [IsManifold J ∞ W] :=
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  OrientedAtlas 4 (space J W)

abbrev InteriorEmbedding (f : C(S,space J W)) :=
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f

def collar (f : C(S,space J W)) :
    Interior.Push (J.interior W) (range ((inclusion J W).comp f)) :=
  (External.collar_push J _ (isCompact_range ((inclusion J W).comp f).continuous)
    (by rintro _ ⟨s,rfl⟩; exact (f s).property)).some

theorem interiorEquivalence : IsEquivalence (inclusion J W) :=
  (External.collar_push J (∅ : Set W) isCompact_empty (empty_subset _)).some.equivalence

theorem interiorConnected : ConnectedSpace (space J W) := by
  let _ := chart_pathConnected (M:=W) J
  let _ := (interiorEquivalence (W:=W) J).connected
  exact inferInstance

variable (o : InteriorOrientation J W) (ef : InteriorEmbedding J f)

def sphereHom (H : Subgroup (FundamentalGroup W w)) : PiThree W w →+ ObstructionVector H := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  letI := interiorConnected (W:=W) J
  letI : ConnectedSpace (J.interior W) := interiorConnected (W:=W) J
  exact Interior.mH o (interiorEquivalence J) hw H

def thetaInAmbient : Additive (FundamentalGroup C(S,C.Total)
    (C.preferred ((inclusion J W).comp f) v b)) →+ ObstructionVector (surfaceImage ((inclusion J W).comp f) v b) := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  exact Interior.theta hw (collar J f) ef C

def indeterminacyInAmbient := (thetaInAmbient J hw C ef).range

def loopRepresentative (γ : Path (C.preferred ((inclusion J W).comp f) v b)
    (C.preferred ((inclusion J W).comp f) v b)) : Track f f :=
  Interior.pushedTrack (collar J f) C.projection C.covering _
    (C.preferred_spec ((inclusion J W).comp f) v b).2.1 γ

def ambientMarkedValue (eg : InteriorEmbedding J g) (A : Track f g) :
    ObstructionVector (surfaceImage ((inclusion J W).comp f) v b) := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  exact C.vectorEquiv (continuousQLiftInAmbient (inclusion J W) (openEmbedding J W).isEmbedding
    A C.projection C.point C.covering (C.preferred ((inclusion J W).comp f) v b)
    (C.preferred_spec ((inclusion J W).comp f) v b).2.1 ef.isEmbedding.injective
    eg.isEmbedding.injective ef.contMDiff eg.contMDiff)

theorem thetaInAmbient_apply (γ : Path (C.preferred ((inclusion J W).comp f) v b)
    (C.preferred ((inclusion J W).comp f) v b)) :
    thetaInAmbient J hw C ef (mappingClass γ) =
      ambientMarkedValue J C ef ef (loopRepresentative J C γ) := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  exact congrArg C.vectorEquiv (Interior.theta_track (collar J f) C.projection C.covering
    C.point (C.over.symm ▸ hw) _ (C.preferred_spec ((inclusion J W).comp f) v b).2.1 ef γ)

theorem theorem_6_1 {n : ℕ} (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (pi : Function.Injective (surfaceHom ((inclusion J W).comp f) v b))
    (coh : H1Vanishing ((piTwoRep W w).comp (surfaceHom ((inclusion J W).comp f) v b))) :
    indeterminacyInAmbient J hw C ef =
      (sphereHom J hw o (surfaceImage ((inclusion J W).comp f) v b)).range ∧
    ∀ γ : Path (C.preferred ((inclusion J W).comp f) v b) (C.preferred ((inclusion J W).comp f) v b),
      ∃ α : PiThree W w, ambientMarkedValue J C ef ef (loopRepresentative J C γ) =
        sphereHom J hw o (surfaceImage ((inclusion J W).comp f) v b) α := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  letI := interiorConnected (W:=W) J
  letI : ConnectedSpace (J.interior W) := interiorConnected (W:=W) J
  have eq : indeterminacyInAmbient J hw C ef =
      (sphereHom J hw o (surfaceImage ((inclusion J W).comp f) v b)).range :=
    Interior.preferred_localization o hw (collar J f) ef C hn genus pi coh
  refine ⟨eq,fun γ => ?_⟩
  rw [← thetaInAmbient_apply J hw C ef γ]
  have m : thetaInAmbient J hw C ef (mappingClass γ) ∈ indeterminacyInAmbient J hw C ef := ⟨_,rfl⟩
  rw [eq] at m
  obtain ⟨a,ha⟩ := m
  exact ⟨a,ha.symm⟩

end SurfaceConcordance.Geometric
