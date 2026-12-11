import SurfaceConcordance.SingleLiftControl
import SurfaceConcordance.ContinuousObstruction

/-! The vanishing argument for a continuous embedded track or an embedded
track with one extra height coordinate. No smoothing of that embedding or
height is used. The joint approximation of both target coordinates takes
place after projection and respects the given relative class. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Set Filter Topology
open scoped Manifold ContDiff
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    {f g : C(S,X)} [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [PathConnectedSpace E]
    (A : Track f g) (p : C(E,X)) (v : E) (hp : IsCoveringMap (p : E → X))
    (F : C(S,E)) (hf : (p : E → X) ∘ F = f) (fi : Function.Injective f)
    (gi : Function.Injective g) (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)

theorem continuousQLift_zero_real (u : C(S × I,ℝ)) (hi : Function.Injective fun z => (A.map z,u z)) :
    continuousQLift A p v hp F hf fi gi sf sg = 0 := by
  have inj : Function.Injective fun z => (SpatialCount.spacetime p (liftedMap A p hp F hf) z,u z) := by
    rw [spacetime_liftedMap]
    exact hi
  let P (L : C(S × I,E × I)) := ∀ b : C(S × I,X × I), SpatialCount.spacetime p L = b →
    ∀ (q : ∀ z, p (SpatialCount.spaceLift L z) = (b z).1)
      (_lc : LocallyConnectedSpace (SpatialCount.Different b (SpatialCount.spaceLift L))),
        SpatialCount.qGeneric p v b (SpatialCount.spaceLift L) q hp = 0
  have close : ∀ᶠ L in 𝓝 (liftedMap A p hp F hf), P L := by
    filter_upwards [SpatialCount.eventually_qGeneric_zero_real p hp v _ u inj] with L ht
    rintro b rfl q lc
    exact ht lc
  obtain ⟨B,h,reg,hb⟩ := exists_generic_lift A p hp F hf fi gi sf sg close
  rw [continuousQLift_eq_of_representative A p v hp F hf fi gi sf sg B h reg]
  letI := covered_hausdorff hp
  exact hb B.map (spacetime_liftedMap B p hp F hf) (B.liftFrom_projects p hp F hf)
    (different_lc B _ fi gi reg)

theorem continuousQLift_zero_embedded (hi : Function.Injective A.map) :
    continuousQLift A p v hp F hf fi gi sf sg = 0 :=
  continuousQLift_zero_real A p v hp F hf fi gi sf sg (.const _ 0)
    (fun _ _ e => hi (congrArg Prod.fst e))

theorem continuousQLift_zero_circle (u : C(S × I,AddCircle (1:ℝ))) (h₀ : ∀ x, u (x,0) = 0)
    (hi : Function.Injective fun z => (A.map z,u z)) :
    continuousQLift A p v hp F hf fi gi sf sg = 0 := by
  obtain ⟨h,proj,_,_⟩ := exists_real_height_rel (u.comp .prodSwap) ∅ h₀ (by simp)
  apply continuousQLift_zero_real A p v hp F hf fi gi sf sg (h.comp .prodSwap)
  intro x y e
  exact hi (Prod.ext (congrArg (fun z : (X × I) × ℝ => z.1) e) ((proj (x.2,x.1)).symm.trans
    ((congrArg (fun r : ℝ => (r : AddCircle (1:ℝ))) (congrArg Prod.snd e)).trans (proj (y.2,y.1)))))

variable [ConnectedSpace S] [ConnectedSpace X] (base : S) {x : X} (accessPath : Path x (f base))

theorem continuousQ_zero_real (u : C(S × I,ℝ)) (hi : Function.Injective fun z => (A.map z,u z)) :
    continuousQ A fi gi sf sg base accessPath = 0 := by
  let C := coverFor base accessPath
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  exact (congrArg C.vectorEquiv (continuousQLift_zero_real A C.projection C.point C.covering
    (C.preferred f base accessPath) (C.preferred_spec f base accessPath).2.1 fi gi sf sg u hi)).trans
    C.vectorEquiv.map_zero

theorem continuousQ_zero_embedded (hi : Function.Injective A.map) :
    continuousQ A fi gi sf sg base accessPath = 0 :=
  continuousQ_zero_real A fi gi sf sg base accessPath (.const _ 0)
    (fun _ _ e => hi (congrArg Prod.fst e))

theorem continuousQ_zero_circle (u : C(S × I,AddCircle (1:ℝ))) (h₀ : ∀ x, u (x,0) = 0)
    (hi : Function.Injective fun z => (A.map z,u z)) :
    continuousQ A fi gi sf sg base accessPath = 0 := by
  let C := coverFor base accessPath
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  exact (congrArg C.vectorEquiv (continuousQLift_zero_circle A C.projection C.point C.covering
    (C.preferred f base accessPath) (C.preferred_spec f base accessPath).2.1 fi gi sf sg u h₀ hi)).trans
    C.vectorEquiv.map_zero
end SurfaceConcordance.Geometric
