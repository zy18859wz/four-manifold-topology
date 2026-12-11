import SurfaceConcordance.HeightParity
import SurfaceConcordance.GenericInvariance

/-! Count *all unordered double points of the raised map* lying over a
nonidentity self-dual label. The point-to-component decomposition is a
bijection of the actual subtypes. -/
noncomputable section
namespace SurfaceConcordance
open Filter Topology Set FamilyParity FamilyLocus CircleCount
open scoped Classical Manifold ContDiff
namespace Raised
variable {M X G : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
    [Group G] {H : Subgroup G}
    (A : C(M,X × I)) (h : C(M,ℝ)) (s : Small h)
    (d : OrderedDouble A → Label H) (D : Coordinate H)

abbrev PointsAt := {u : UnorderedDouble (circleMap A h) // (unorderedCircle A h s u).val ∈ locus d D}

abbrev Pieces := (k : LabelComponents d D) ×
  ↥(componentSet k.val ∩ forgetOrder '' zeroes A h)

def combine (w : Pieces A h d D) : PointsAt A h s d D :=
  ⟨(unorderedCircle A h s).symm ⟨w.2.val,w.2.property.2⟩,by
    rw [Homeomorph.apply_symm_apply]
    exact labelled_subset d D w.1 w.2.property.1⟩

theorem combine_bijective (swap : ∀ q, d q.swap = reverseLabel H (d q)) (lc : IsLocallyConstant d) :
    Function.Bijective (combine A h s d D) := by
  constructor
  · rintro ⟨k,x⟩ ⟨j,y⟩ eq
    have e : x.val = y.val := congrArg Subtype.val
      ((unorderedCircle A h s).symm.injective (congrArg Subtype.val eq))
    have a : k = j := Subtype.ext <| (show ConnectedComponents.mk x.val = k.val from x.property.1).symm.trans
      ((congrArg ConnectedComponents.mk e).trans y.property.1)
    subst j
    exact congrArg (Sigma.mk k) (Subtype.ext e)
  · intro q
    obtain ⟨k,hk⟩ := covers_locus d D swap lc ⟨_,q.property⟩
    exact ⟨⟨k,⟨_,hk,(unorderedCircle A h s q.val).property⟩⟩,
      Subtype.ext ((unorderedCircle A h s).symm_apply_apply q.val)⟩

theorem label_parity [Finite (LabelComponents d D)] [Finite (Crossed A H d)]
    (swap : ∀ q, d q.swap = reverseLabel H (d q)) (lc : IsLocallyConstant d)
    (circles : ∀ k : LabelComponents d D, Nonempty (componentSet k.val ≃ₜ Round))
    (simple : ∀ q, d q = D.val → delta A h q = 0 → ∃ U ∈ 𝓝 q, InjOn (delta A h) U) :
    (Nat.card (PointsAt A h s d D) : ZMod 2) = genericVector d D := by
  letI := Fintype.ofFinite (LabelComponents d D)
  have hs (k : LabelComponents d D) (q) (hq : q ∈ orderedOver k.val) :=
    simple q (k.property q hq)
  haveI : ∀ k : LabelComponents d D, Finite ↥(componentSet k.val ∩ forgetOrder '' zeroes A h) :=
    fun k => (finite_component_zeroes A h k.val (circles k) (hs k)).to_subtype
  let e := Equiv.ofBijective _ (combine_bijective A h s d D swap lc)
  rw [← Nat.card_congr e, coordinate_as_sum d D circles]
  unfold Pieces
  rw [Nat.card_sigma,Nat.cast_sum]
  exact Finset.sum_congr rfl (fun k _ => component_parity A h k.val (circles k) (hs k))

end Raised

namespace Geometric
open Raised
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    {f g : C(S,X)} [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [CompactSpace S] [T2Space S] [T2Space X] [PathConnectedSpace E]

theorem height_parity (A : Track f g) (p : C(E,X)) (v : E) (hp : IsCoveringMap (p : E → X))
    (F : C(S,E)) (hf : (p : E → X) ∘ F = f) (fi : Function.Injective f)
    (gi : Function.Injective g) (reg : Generic A) (h : C(S × I,ℝ)) (s : Raised.Small h)
    (D : Coordinate (pointedSubgroup p v))
    (simple : ∀ q, delta A.map h q = 0 → ∃ U ∈ 𝓝 q, InjOn (delta A.map h) U) :
    (Nat.card (PointsAt A.map h s (SpatialCount.mapLabel p v A.map (A.liftFrom p hp F hf)
      (A.liftFrom_projects p hp F hf)) D) : ZMod 2) = qLift A p v hp F hf fi gi reg D := by
  let L := A.liftFrom p hp F hf
  let hL := A.liftFrom_projects p hp F hf
  letI := chart_locallyPathConnected (M:=X) (𝓡 4)
  letI := covered_hausdorff hp
  letI := different_lc A L fi gi reg
  letI := SpatialCount.finite_crossed p v A.map L hL hp
  letI := finite_labelComponents p v A.map L hL hp D
  exact label_parity A.map h s (SpatialCount.mapLabel p v A.map L hL) D
    (fun q => fiberPairLabel_swap p v (SpatialCount.spatialEq p A.map L hL q))
    (SpatialCount.locallyConstant p v A.map L hL hp)
    (component_circle A p v L hL hp fi gi reg D) (fun q _ => simple q)
end Geometric
end SurfaceConcordance
