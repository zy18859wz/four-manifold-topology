import SurfaceConcordance.EightMarked
import SurfaceConcordance.EightInterior
import SurfaceConcordance.Aspherical
noncomputable section
namespace SurfaceConcordance.Geometric
open Topology Set SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {W S HW : Type*} [TopologicalSpace W] [TopologicalSpace S] [TopologicalSpace HW]
  (J : ModelWithCorners ℝ (Euc 4) HW) [ChartedSpace HW W] [IsManifold J ∞ W]
  [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
  [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S]
  [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
  {f g : C(S,space J W)} {v : S} {w : W} (hw : w ∈ J.interior W) {b : Path w (f v).val}
  (C : SubgroupCover w (surfaceImage ((inclusion J W).comp f) v b))
  (ef : InteriorEmbedding J f) (eg : InteriorEmbedding J g)

set_option Elab.async false
local notation "incJ" => inclusion J W
local notation "Start" => SubgroupCover.preferred (ContinuousMap.comp (inclusion J W) f) v b C
local notation "Mark" => EndMark (ContinuousMap.comp (inclusion J W) f) (ContinuousMap.comp (inclusion J W) g) v b C
local notation "Val" => ambientMarkedValue J C ef eg
local notation "Ind" => indeterminacyInAmbient J hw C ef

theorem ambient_value_zero_embedded (A : Track f g) (inj : Function.Injective A.map) :
    Val A = 0 := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  let hf := (C.preferred_spec ((incJ).comp f) v b).2.1
  have hz := continuousQLiftInAmbient_zero_real (incJ) (openEmbedding J W).isEmbedding A
    C.projection C.point C.covering Start hf ef.isEmbedding.injective eg.isEmbedding.injective
    ef.contMDiff eg.contMDiff (ContinuousMap.const _ (0:ℝ))
    (fun _ _ e => inj (congrArg Prod.fst e))
  exact (congrArg C.vectorEquiv hz).trans C.vectorEquiv.map_zero

theorem ambientObstruction_zero_of_embedded (m : Mark) (A : Track f g)
    (ha : m.IsMarked (A.intoAmbient (incJ))) (inj : Function.Injective A.map) :
    ambientObstruction J hw C ef eg m = 0 :=
  (ambientObstruction_zero_iff J hw C ef eg m).mpr
    ⟨A,ha,ambient_value_zero_embedded J C ef eg A inj⟩

theorem ambient_value_relative (A B : Track f g) (h : RelEnds A B) : Val A = Val B := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  exact congrArg C.vectorEquiv (continuousQLiftInAmbient_relEnds (incJ)
    (openEmbedding J W).isEmbedding A C.projection C.point C.covering Start
    (C.preferred_spec ((incJ).comp f) v b).2.1 ef.isEmbedding.injective eg.isEmbedding.injective
    ef.contMDiff eg.contMDiff B h)

/-- The evaluation argument takes place in the open interior, with the
actual restriction of the given subgroup cover. The original whisker
is allowed to leave the interior. -/
theorem proposition_2_13_ambient (asph : HasContractibleCover W)
    {n : ℕ} (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (pi : Function.Injective (FundamentalGroup.map ((incJ).comp f) v)) :
    Ind = ⊥ := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  letI := interiorConnected (W:=W) J
  letI : ConnectedSpace (J.interior W) := interiorConnected (W:=W) J
  let p := C.projection
  let hp := C.covering
  let hf := (C.preferred_spec ((incJ).comp f) v b).2.1
  let D := collar J f
  letI : PathConnectedSpace (Interior.pre (J.interior W) p) := (D.lift p hp).equivalence.connected
  let R := Interior.restricted (U:=J.interior W) p Start hf
  let hr := Interior.restricted_eq (U:=J.interior W) p Start hf
  let q := Interior.proj (J.interior W) p
  have h := C.preferred_spec ((incJ).comp f) v b
  have bij := (preferredLiftFundamentalEquiv p hp C.point ((incJ).comp f) v
    (C.access ((incJ).comp f) v b) (C.image_at_mark ((incJ).comp f) v b) Start h.1 hf pi).bijective
  have rb := Interior.restricted_bijective D p hp Start hf v bij
  have cases : Subgroup.center (FundamentalGroup S v) = ⊥ ∨ Nonempty (S ≃ₜ TwoTorus) := by
    rcases eq_or_lt_of_le hn with e|lt
    · exact Or.inr (External.closed_surface_torus S v (e.symm ▸ genus))
    · exact Or.inl (External.closed_surface_centerless S v n lt genus)
  have detect := External.gottlieb_evaluation_injective 2 4 S (space J W)
    (interior_contractible_cover J asph) v f
  apply bot_unique
  intro a ha
  obtain ⟨A,hA,rfl⟩ := (ambient_return_iff J hw C ef a).mp ha
  have ter := (Interior.returns (U:=J.interior W) p hp R Start (fun _ => rfl) A hr hf).mpr hA
  obtain ⟨B,hB,emb,_⟩ := deform_return_to_embedded q R hr v (hp.restrictPreimage _)
    ef.isEmbedding.injective rb cases detect A ter
  exact show ambientMarkedValue J C ef ef A = 0 from
    (ambient_value_relative J C ef ef A B hB).trans (ambient_value_zero_embedded J C ef ef B emb)

end SurfaceConcordance.Geometric
