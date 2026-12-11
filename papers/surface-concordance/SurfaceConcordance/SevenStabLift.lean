import SurfaceConcordance.SevenTubeFamily
import SurfaceConcordance.SevenBallSimple
import SurfaceConcordance.SevenPatchFamily

noncomputable section
namespace SurfaceConcordance.Handle
open Set Topology Manifold Filter Geometric
open Band Band.Family Exterior CircleCount GraphBuild.Stabilize
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The lift of the actual dual sphere through the point of the
preferred initial lift. The terminal equality is forced by constancy
of the lifted trace at the common point. -/
theorem lift_marked_dual {S Y W : Type*}
    [TopologicalSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    [TopologicalSpace Y] [TopologicalSpace W]
    {f g : C(S,Y)} (i : C(Y,W)) (d : C(Round,Y)) (s : S) (t : Round) (hit : f s = d t)
    {v : S} {w : W} {b : Path w (i (f v))} {C : SubgroupCover w (surfaceImage (i.comp f) v b)}
    (m : EndMark (i.comp f) (i.comp g) v b C) (A : Track f g)
    (mark : m.IsMarked (A.intoAmbient i))
    (fixed : ∀ r,(A.map (s,r)).1 = d t) :
    ∃ liftD : C(Round,C.Total), (C.projection : C.Total → W) ∘ liftD = i.comp d ∧
      C.preferred (i.comp f) v b s = liftD t ∧ m.terminal s = liftD t := by
  letI := round_simple
  letI := chart_locallyPathConnected (M:=Round) (𝓡 2)
  let P := C.preferred (i.comp f) v b
  have proj : C.projection (P s) = (i.comp d) t :=
    (congrFun (C.preferred_spec (i.comp f) v b).2.1 s).trans (congrArg i hit)
  have h : ∃! D : C(Round,C.Total),D t = P s ∧ (C.projection : C.Total → W) ∘ D = i.comp d := by
    apply C.covering.existsUnique_continuousMap_lifts_of_range_le proj
    rintro _ ⟨r,rfl⟩
    rw [Subsingleton.elim r 1,map_one]
    exact Subgroup.one_mem _
  obtain ⟨D,⟨at_t,dproj⟩,_⟩ := h
  obtain ⟨L,spatial,start,finish⟩ := (m.isMarked_iff _).mp mark
  have hL (r : I) : C.projection (L (s,r)) = i (d t) :=
    (spatial _).trans (congrArg i (fixed r))
  have same : L (s,1) = L (s,0) :=
    C.covering.const_of_comp (L.continuous.comp (continuous_const.prodMk continuous_id))
      (fun a b => (hL a).trans (hL b).symm) 1 0
  exact ⟨D,dproj,at_t.symm,(finish s).symm.trans (same.trans ((start s).trans at_t.symm))⟩

end SurfaceConcordance.Handle
