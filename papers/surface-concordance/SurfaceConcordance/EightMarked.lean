import SurfaceConcordance.CellMarkedDifference
import SurfaceConcordance.MarkedIndeterminacy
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

/-- Push the prescribed homotopy in the full subgroup cover off the
boundary. Both maps in the cover, including the specified end sheet, are fixed. -/
theorem ambient_exists_marked (m : Mark) :
    ∃ A : Track f g,m.IsMarked (A.intoAmbient (incJ)) := by
  let i := incJ
  let p := C.projection
  let hp := C.covering
  let hf := (C.preferred_spec (i.comp f) v b).2.1
  let K := range (i.comp f) ∪ range (i.comp g)
  have ck : IsCompact K :=
    (isCompact_range (i.comp f).continuous).union (isCompact_range (i.comp g).continuous)
  have sub : K ⊆ J.interior W := by
    rintro _ (⟨x,rfl⟩|⟨x,rfl⟩)
    · exact (f x).property
    · exact (g x).property
  obtain ⟨D⟩ := External.collar_push J K ck sub
  let R := (D.lift p hp).retract
  let L := Interior.restricted (U:=J.interior W) p Start hf
  let T := Interior.restricted (U:=J.interior W) p m.terminal m.projects
  have hl : R.comp Start = L := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact (D.lift p hp).fix 1 _ (show p (Start x) ∈ K from .inl ⟨x,(congrFun hf x).symm⟩)
  have ht : R.comp m.terminal = T := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact (D.lift p hp).fix 1 _
      (show p (m.terminal x) ∈ K from .inr ⟨x,(congrFun m.projects x).symm⟩)
  have hom : L.Homotopic T := by
    rw [← hl,← ht]
    exact (ContinuousMap.Homotopic.refl R).comp m.homotopic
  obtain ⟨H⟩ := hom
  let q := Interior.proj (J.interior W) p
  let hL := Interior.restricted_eq (U:=J.interior W) p Start hf
  let hT := Interior.restricted_eq (U:=J.interior W) p m.terminal m.projects
  let A := Track.ofLiftedHomotopy q hL hT H
  refine ⟨A,?_⟩
  letI : PathConnectedSpace (Interior.pre (J.interior W) p) := (D.lift p hp).equivalence.connected
  have eq := Interior.lifted (U:=J.interior W) p hp A L hL Start hf (fun _ => rfl)
  have last := Track.terminalLift_ofLiftedHomotopy q (hp.restrictPreimage _) hL hT H
  apply ContinuousMap.ext
  intro x
  exact (DFunLike.congr_fun eq (x,1)).symm.trans (congrArg Subtype.val (DFunLike.congr_fun last x))

theorem ambient_prepend (L : Track f f) (A : Track f g)
    (hl : (EndMark.loopMark ((inclusion J W).comp f) v b C).IsMarked (L.intoAmbient (incJ))) :
    Val (Concat.concat L A) = ambientMarkedValue J C ef ef L + Val A := by
  letI := euclidean J W
  letI := manifold J W
  letI : ChartedSpace (Euc 4) (J.interior W) := euclidean J W
  letI : IsManifold (𝓡 4) ∞ (J.interior W) := manifold J W
  letI := chart_locallyPathConnected (M:=W) J
  let hf := (C.preferred_spec ((inclusion J W).comp f) v b).2.1
  unfold ambientMarkedValue
  rw [continuousQLiftInAmbient_concat (incJ) (openEmbedding J W).isEmbedding L A
    C.projection C.point C.covering Start Start hf hf ef.isEmbedding.injective
    ef.isEmbedding.injective eg.isEmbedding.injective ef.contMDiff ef.contMDiff eg.contMDiff hl,map_add]

theorem proposition_2_10_ambient (m : Mark) (A : Track f g)
    (ha : m.IsMarked (A.intoAmbient (incJ))) :
    {z | ∃ B : Track f g,m.IsMarked (B.intoAmbient (incJ)) ∧ Val B = z} =
      {z | ∃ r ∈ Ind,z = Val A + r} := by
  ext z
  constructor
  · rintro ⟨B,hb,rfl⟩
    exact ⟨_,ambient_difference J hw C ef eg m A B ha hb,
      by rw [← add_assoc,ZModModule.add_self,zero_add]⟩
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨L,hl,e⟩ := (ambient_return_iff J hw C ef r).mp hr
    refine ⟨Concat.concat L A,?_,?_⟩
    · rw [ambient_concat]; exact m.prepend_loop hl ha
    · rw [ambient_prepend J C ef eg L A hl,e,add_comm]

def ambientObstruction (m : Mark) :
    ObstructionVector (surfaceImage ((inclusion J W).comp f) v b) ⧸ Ind :=
  QuotientAddGroup.mk (Val (ambient_exists_marked J C m).choose)

theorem ambientObstruction_eq (m : Mark) (A : Track f g)
    (ha : m.IsMarked (A.intoAmbient (incJ))) :
    ambientObstruction J hw C ef eg m = QuotientAddGroup.mk (Val A) := by
  let B := (ambient_exists_marked J C m).choose
  apply QuotientAddGroup.eq.mpr
  change -Val B + Val A ∈ Ind
  rw [show -Val B = Val B from neg_eq_iff_add_eq_zero.mpr (ZModModule.add_self _)]
  exact ambient_difference J hw C ef eg m B A (ambient_exists_marked J C m).choose_spec ha

theorem ambientObstruction_zero_iff (m : Mark) :
    ambientObstruction J hw C ef eg m = 0 ↔
      ∃ A : Track f g,m.IsMarked (A.intoAmbient (incJ)) ∧ Val A = 0 := by
  obtain ⟨A,ha⟩ := ambient_exists_marked J C m
  constructor
  · intro h
    rw [ambientObstruction_eq J hw C ef eg m A ha] at h
    change (0 : ObstructionVector _) ∈ {z | ∃ B : Track f g,m.IsMarked (B.intoAmbient (incJ)) ∧ Val B = z}
    rw [proposition_2_10_ambient J hw C ef eg m A ha]
    exact ⟨_,(QuotientAddGroup.eq_zero_iff _).mp h,(ZModModule.add_self _).symm⟩
  · rintro ⟨B,hb,e⟩
    rw [ambientObstruction_eq J hw C ef eg m B hb,e]
    rfl

end SurfaceConcordance.Geometric
