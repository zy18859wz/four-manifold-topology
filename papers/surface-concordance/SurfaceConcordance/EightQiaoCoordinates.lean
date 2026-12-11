import SurfaceConcordance.EightQiaoWinding

/-! The two coordinates calculated on an actual track. The signed second
coordinate is the first angular lift minus the second, without choosing
a principal interval or identifying the two preimages. -/
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Geometric Raised CategoryTheory
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

theorem project_paths {E X Y : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(E,X)) (q : C(X,Y)) {v x y : E} (a : Path v x) (b : Path v y) (e : p x = p y) :
    FundamentalGroup.map q (p v) (loopFromPaths (FundamentalGroupoid.map p)
       (FundamentalGroupoid.fromPath ⟦a⟧) (FundamentalGroupoid.fromPath ⟦b⟧)
       (congrArg FundamentalGroupoid.mk e)) =
      loopFromPaths (FundamentalGroupoid.map (q.comp p))
       (FundamentalGroupoid.fromPath ⟦a⟧) (FundamentalGroupoid.fromPath ⟦b⟧)
       (congrArg FundamentalGroupoid.mk (congrArg q e)) := by
  apply End.ext
  let P := FundamentalGroupoid.map p
  let Q := FundamentalGroupoid.map q
  change Q.map (P.map (FundamentalGroupoid.fromPath ⟦a⟧) ≫
    eqToHom (congrArg FundamentalGroupoid.mk e) ≫ inv (P.map (FundamentalGroupoid.fromPath ⟦b⟧))) = _
  rw [Functor.map_comp,Functor.map_comp,Functor.map_inv,eqToHom_map]
  rfl

theorem pair_coordinates {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [PathConnectedSpace E]
    (p : C(E,X)) (v : E) (x y : E × ℝ) (e : productProjection p x = productProjection p y) :
    let i := index p v (fiberPairLabel (productProjection p) (v,0) x y e)
    i.1 = fiberPairLabel p v x.1 y.1 (congrArg Prod.fst e) ∧ (i.2:ℝ) = x.2-y.2 := by
  let a := PathConnectedSpace.somePath (v,(0:ℝ)) x
  let b := PathConnectedSpace.somePath (v,(0:ℝ)) y
  rw [fiberPairLabel_eq_of_paths _ _ _ a b,index_loop]
  constructor
  · dsimp only
    rw [project_paths _ _ a b e,fiberPairLabel_eq_of_paths p v _ (a.map continuous_fst) (b.map continuous_fst)]
    rfl
  · dsimp only
    rw [project_paths _ _ a b e]
    exact winding_formula (a.map continuous_snd) (b.map continuous_snd) (congrArg Prod.snd e)

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
  [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X] [CompactSpace X] [CompactSpace S] [ConnectedSpace S] [ConnectedSpace X]
  {f g : C(S,X)} (F : Track (flat f) (flat g))
  (s : S) {x : X} (b : Path x (f s))

theorem ordered_coordinates (r : OrderedDouble F.map) :
    (orderedIndex F s b r).1 = preferredSpatialLabel (spatial F) s b (drop F r) ∧
      ((orderedIndex F s b r).2:ℝ) = angle F r.val.1 - angle F r.val.2 :=
  pair_coordinates (coverFor s b).projection (coverFor s b).point _ _
    (SpatialCount.spatialEq _ F.map _ (lifted_proj F s b) r)

end SurfaceConcordance.Qiao.Full
