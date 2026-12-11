import SurfaceConcordance.EightQiaoSum
import SurfaceConcordance.FamilyLocusBoundary
import SurfaceConcordance.RelativeCollars
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Geometric Raised Filter Topology Manifold Set FamilyLocus
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
  [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
  [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
  {f g : C(S,X)} (T : I → Track (flat f) (flat g))
attribute [local instance] GraphBuild.Separation.angularAtlas GraphBuild.Separation.angularManifold

variable (c : Continuous fun z : Box S => (T z.1).map z.2)
  (s : S) {x : X} (b : Path x (f s))

def familyMap : C(Box S,(X × Raised.Circle) × I) := ⟨_,c⟩

include c in
/-- Endpoint lifts normalized by the same initial path fit together continuously. -/
theorem continuous_lifted :
    Continuous (fun z : Box S => lifted (T z.1) s b z.2) := by
  let K := coverFor s b
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  let p := productProjection K.projection
  let hp := productProjection_covering K.projection K.covering
  let F := (zeroReal K.Total).comp (K.preferred f s b)
  have hF : (p : K.Total × ℝ → X × Raised.Circle) ∘ F = flat f := by
    funext u
    exact Prod.ext (congrFun (K.preferred_spec f s b).2.1 u) (by simp [p,F,zeroReal,flat,productProjection])
  have uniq (r : I) : lifted (T r) s b = (T r).liftFrom p hp F hF := by
    apply (T r).liftFrom_unique p hp F hF _ (lifted_proj _ _ _)
    intro z
    exact Prod.ext ((spatial (T r)).liftFrom_start K.projection K.covering
      (K.preferred f s b) (K.preferred_spec f s b).2.1 z) (angle_zero _ z)
  exact (Track.continuous_family_lift p hp F hF T c).congr fun z =>
    DFunLike.congr_fun (uniq z.1).symm z.2

def familyLifted : C(Box S,(coverFor s b).Total × ℝ) := ⟨_,continuous_lifted T c s b⟩

def familyIndex :=
  let K := coverFor s b
  index K.projection K.point ∘
    familyLabel (productProjection K.projection) (K.point,0) (familyMap T c) (familyLifted T c s b)
      (fun z => lifted_proj (T z.1) s b z.2)

theorem familyIndex_slice (r : I) (q : OrderedDouble (T r).map) :
    familyIndex T c s b (orderedIncl (familyMap T c) r q) = orderedIndex (T r) s b q := rfl

theorem familyIndex_swap (q : OrderedDouble (total (familyMap T c))) :
    familyIndex T c s b q.swap = SignedTarget.reverse _ (familyIndex T c s b q) := by
  simp only [familyIndex,Function.comp_apply]
  rw [familyLabel_swap,index_reverse]

theorem familyIndex_lc : IsLocallyConstant (familyIndex T c s b) := by
  letI := chart_locallyPathConnected (M:=X) (𝓡 4)
  letI := chart_locallyPathConnected (M:=Raised.Circle) 𝓘(ℝ,ℝ)
  exact (familyLabel_lc _ _ _ _ _ (productProjection_covering _ (coverFor s b).covering)).comp _

theorem familyIndex_nonunit :
    IsCompact {q | familyIndex T c s b q ≠ SignedTarget.unitIndex _} := by
  let K := coverFor s b
  have eq (d : Label (ambientGroup K.projection K.point)) :
      index K.projection K.point d = SignedTarget.unitIndex _ ↔ d = label _ 1 := by
    change split _ _ _ _ d = _ ↔ _
    rw [← split_unit _ _ _ (product_image K.projection K.point)]
    exact (split_bij _ _ _ _).1.eq_iff
  have h := compact_nonidentity (productProjection K.projection) (K.point,0) (familyMap T c) (familyLifted T c s b)
      (fun z => lifted_proj (T z.1) s b z.2) (productProjection_covering _ K.covering)
  convert h using 1
  ext q
  exact not_congr (eq (familyLabel (productProjection K.projection) (K.point,0) (familyMap T c)
    (familyLifted T c s b) (fun z => lifted_proj (T z.1) s b z.2) q))

theorem compact_fiber (i) (hi : i ≠ SignedTarget.unitIndex _) :
    IsCompact {q | familyIndex T c s b q = i} :=
  (familyIndex_nonunit T c s b).of_isClosed_subset ((familyIndex_lc T c s b).isClopen_fiber i).isClosed
    (fun _ h e => hi (h.symm.trans e))

end SurfaceConcordance.Qiao.Full
