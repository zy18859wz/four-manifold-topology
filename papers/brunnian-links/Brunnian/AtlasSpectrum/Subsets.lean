module

public import Brunnian.AtlasSpectrum.Restriction
public import Brunnian.Collar.Main

/-!
# Realizing charted subsets in the ambient model

Given a diffeomorphism onto a subset of a charted manifold, choose
a realization whose points have exactly the same ambient coordinates.
For an open subset the inclusion itself gives a canonical smooth
structure up to the identity diffeomorphism.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function Topology

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas 4 E} {B : Atlas 4 F} {U : Set E} {f : F → E}

theorem Atlas.Diffeomorphism.asEmbedding (h : B.Diffeomorphism A f univ U) :
    B.Embedding A f univ univ := ⟨mapsTo_univ _ _,h.smooth,h.inverse⟩

theorem Atlas.open_subset (A : Atlas 4 E) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ D : Atlas 4 U, D.Diffeomorphism A Subtype.val univ U := by
  let _ := hne.to_subtype
  obtain ⟨D,hD⟩ := A.pullback ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  let r : E → U := invFun Subtype.val
  have hl : LeftInverse r Subtype.val := leftInverse_invFun Subtype.val_injective
  have hr : EqOn (Subtype.val ∘ r) id U := fun y hy => congrArg Subtype.val (hl ⟨y,hy⟩)
  have hc : ContinuousOn r U :=
    IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr (continuousOn_id.congr hr)
  refine ⟨D,⟨fun x _ => x.property,hD.smooth,r,fun x _ => hl x,?_⟩,
    fun y hy => ⟨⟨y,hy⟩,trivial,rfl⟩⟩
  exact (hD.smooth_lift hc ((A.smooth_id _).congr hr)).mono (by
    rintro _ ⟨x,_,rfl⟩
    exact x.property)

namespace Realization
variable (P : Realization A)

theorem decode_diff (M : Four) (e : M.pts = P.point '' U) :
    (Atlas.native M).Diffeomorphism A (P.decode ∘ Subtype.val) univ U := by
  have hp (z : M.pts) : z.val = P.point (P.decode z) := by
    obtain ⟨x,_,hz⟩ := e.le z.property
    exact (P.point_decode (hz ▸ P.mem x)).symm
  apply ((native M).diff_iff P (a := id) (fun z _ => hp z)).mpr
  rw [(native M).full,← e]
  exact IsDiff.id M.pts

theorem on_subset (h : B.Diffeomorphism A f univ U) (M : Four)
    (e : M.pts = P.point '' U) :
    ∃ R : Realization B, R.body.pts = M.pts ∧ ∀ z, R.point z = P.point (f z) := by
  have hg := P.decode_diff M e
  obtain ⟨k,hk,hl,_⟩ := h.inverse_exists
  let R := parametrized M (hk.comp hg)
  refine ⟨R,rfl,fun z => ?_⟩
  let t : M.pts := ⟨P.point (f z),e.ge (mem_image_of_mem _ (h.maps (mem_univ _)))⟩
  have eq : R.identify t = z := by
    change k (P.decode (P.point (f z))) = z
    rw [P.decode_point]
    exact hl (mem_univ z)
  exact congrArg Subtype.val (R.identify.symm_apply_eq.mpr eq.symm)

theorem on_image [ConnectedSpace F] (W : Whitney) (h : B.Diffeomorphism A f univ U) :
    ∃ R : Realization B, R.body.pts = P.point '' U ∧ ∀ z, R.point z = P.point (f z) := by
  let _ := P.identify.t2Space
  let _ := P.identify.symm.isInducing.secondCountableTopology
  let _ := h.asEmbedding.isEmbedding.t2Space
  let _ := h.asEmbedding.isEmbedding.isInducing.secondCountableTopology
  obtain ⟨Q⟩ := B.realization W
  let a := Q.express P f
  have ha := (Q.diff_iff P (a := a) (fun z _ => Q.express_apply P f z)).mp h
  rw [Q.full] at ha
  have pc : PathConnectedSpace (P.point '' U) := by
    apply isPathConnected_iff_pathConnectedSpace.mp
    rw [← ha.image]
    exact (isPathConnected_iff_pathConnectedSpace.mpr Q.body.pc).image'
      ha.smooth.continuousOn
  let M : Four := {
    pts := P.point '' U
    base := ⟨a Q.body.base,ha.maps Q.body.base.property⟩
    pc := pc
    manifold := ha.manifoldDim Q.body.manifold }
  exact P.on_subset h M rfl

include P in
theorem open_interior : IsOpen A.interior := by
  obtain ⟨U,hU,e⟩ := Partner.relative_inside Subset.rfl P.body.manifold
  have eq : A.interior = P.point ⁻¹' U := by
    ext x
    rw [← P.mem_interior,e]
    exact and_iff_right (P.mem x)
  rw [eq]
  exact hU.preimage P.embedding.continuous

include P in
theorem interior_atlas (C : InteriorCollar) :
    ∃ D : Atlas 4 A.interior, D.Diffeomorphism A Subtype.val univ A.interior := by
  obtain ⟨I,_,_,he,_⟩ := C P.body
  obtain ⟨x,hx,_⟩ := P.interior.ge (he.le I.base.property)
  exact A.open_subset P.open_interior ⟨x,hx⟩

end Realization
end Brunnian.Classifying
