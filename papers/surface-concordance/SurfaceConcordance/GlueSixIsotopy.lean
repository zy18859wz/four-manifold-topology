import SurfaceConcordance.GlueSixPairs
import SurfaceConcordance.FamilyCover

/-! The isotopy of a marked regular homotopy in the double cover.
There is no genericity or patch hypothesis on the way double pairs arise. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open Manifold Filter

section
variable {S E W : Type*} [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace W]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) W] [ChartedSpace (Euc 4) E]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ E]
    [SecondCountableTopology S] [SecondCountableTopology E]
    [T2Space E] [T2Space S] [CompactSpace S]

theorem regular_lift (p : C(E,W)) (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ p)
    (L : C(S × I,E)) (u : S × I → W) (proj : ∀ z,p (L z) = u z)
    (sm : ContMDiff (cyl 2) (𝓡 4) ∞ u)
    (reg : ∀ t : I,IsImmersion (𝓡 2) (𝓡 4) ∞ (fun y => u (y,t)))
    (inj : ∀ t : I,Function.Injective (fun y => L (y,t))) :
    ContMDiff (cyl 2) (𝓡 4) ∞ L ∧
      ∀ t : I,IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun y => L (y,t)) := by
  have se : ContMDiff (cyl 2) (𝓡 4) ∞ L := by
    have h : ContMDiff (cyl 2) (𝓡 4) ∞ ((p : E → W) ∘ L) := by
      rw [show (p : E → W) ∘ L = u from funext proj]
      exact sm
    intro z
    have d := dp (L z)
    apply (d.contMDiffAt_localInverse.comp z (f:=(p : E → W) ∘ L) (h z)).congr_of_eventuallyEq
    filter_upwards [L.continuous.continuousAt.eventually d.localInverse_eventuallyEq_left]
      with w hw using hw.symm
  refine ⟨se,fun t => ?_⟩
  let A := fun y => L (y,t)
  have sa : ContMDiff (𝓡 2) (𝓡 4) ∞ A := se.comp (contMDiff_id.prodMk contMDiff_const)
  refine ⟨?_,(sa.continuous.isClosedEmbedding (inj t)).isEmbedding⟩
  apply IsImmersionOfComplement.isImmersion (F:=Euc 2)
  intro z
  apply External.interior_rank (𝓡 2) (𝓡 4) (Euc 2) (by simp [Euc]) A z
    BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint (Eventually.of_forall sa)
  have eq : (p : E → W) ∘ A = fun y => u (y,t) := funext (fun y => proj (y,t))
  have d := mfderiv_comp z (dp.contMDiff.mdifferentiable (by simp) (A z))
    (sa.mdifferentiable (by simp) z)
  rw [eq] at d
  intro b c h
  have v := congrArg (mfderiv (𝓡 4) (𝓡 4) p (A z)) h
  rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,← d] at v
  exact (reg t).mfderiv_injective (by simp) z v
end

variable {S W : Type*} [TopologicalSpace S] [TopologicalSpace W]
  [LocallyPathConnectedSpace W] [LocallyPathConnectedSpace S] [PathConnectedSpace S]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) W]
  [IsManifold (𝓡 2) ∞ S] [SecondCountableTopology S] [T2Space S] [CompactSpace S]
  {x : W} {f g : C(S,W)} (s : S) (a : Path x (f s))
  (C : SubgroupCover x (surfaceImage f s a)) (m : EndMark f g s a C)
  (χ : FundamentalGroup W x →* Bit) (kill : surfaceImage f s a ≤ χ.ker)
  (D : SubgroupCover x χ.ker) [ChartedSpace (Euc 4) D.Total] [IsManifold (𝓡 4) ∞ D.Total]
  [SecondCountableTopology D.Total] [T2Space D.Total]
  (dp : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ D.projection)

include kill dp in
theorem marked_isotopy :
    ∃ j : C(C.Total,D.Total), j C.point = D.point ∧ D.projection.comp j = C.projection ∧
    ∀ (A : Track f g), m.IsMarked A → (∀ z,(A.map z).2 = z.2) →
    ContMDiff (cyl 2) (𝓡 4) ∞ (fun z => (A.map z).1) →
    (∀ t : I,IsImmersion (𝓡 2) (𝓡 4) ∞ (fun y => (A.map (y,t)).1)) →
    (∀ z : OrderedDouble A.map,∃ t : FundamentalGroup W x,χ t = oddBit ∧
      SpatialCount.mapLabel C.projection C.point A.map
        (A.liftFrom C.projection C.covering (C.preferred f s a) (C.preferred_spec f s a).2.1)
        (A.liftFrom_projects _ _ _ _) z =
        label _ (C.over.symm ▸ t : FundamentalGroup W (C.projection C.point))) →
    ∃ L : C(S × I,D.Total), (∀ z,D.projection (L z) = (A.map z).1) ∧
      (∀ y,L (y,0) = j (C.preferred f s a y)) ∧ (∀ y,L (y,1) = j (m.terminal y)) ∧
      ContMDiff (cyl 2) (𝓡 4) ∞ L ∧
      ∀ t : I,IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun y => L (y,t)) := by
  obtain ⟨j,hj,comm⟩ := factors C χ kill D
  refine ⟨j,hj,comm,fun A mark lev sm reg odd => ?_⟩
  let F := C.preferred f s a
  let hf := (C.preferred_spec f s a).2.1
  let K := A.liftFrom C.projection C.covering F hf
  let L := j.comp K
  have proj (z) : D.projection (L z) = (A.map z).1 :=
    (DFunLike.congr_fun comm (K z)).trans (A.liftFrom_projects _ _ _ _ z)
  refine ⟨L,proj,fun y => congrArg j (A.liftFrom_start _ _ _ _ y),
    fun y => congrArg j (DFunLike.congr_fun mark y),
    regular_lift D.projection dp L _ proj sm reg ?_⟩
  intro t y z eq
  by_contra ne
  have h : A.map (y,t) = A.map (z,t) := Prod.ext
    ((proj _).symm.trans ((congrArg D.projection eq).trans (proj _)))
    ((lev (y,t)).trans (lev (z,t)).symm)
  let d : OrderedDouble A.map := ⟨((y,t),(z,t)),fun q => ne (congrArg Prod.fst q),h⟩
  obtain ⟨w,hw,lab⟩ := odd d
  exact odd_pair C χ kill D j hj comm (SpatialCount.spatialEq C.projection A.map K
    (A.liftFrom_projects _ _ _ _) d) w hw lab eq

end SurfaceConcordance.Sum.Glue.Six
