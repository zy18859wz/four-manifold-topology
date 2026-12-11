import SurfaceConcordance.MoveRealize

/-! The connected component in the full covering of the ambient space.
The chart is an actual covering of its open image and its lifted image is
exactly the component meeting the preferred boundary lift. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}

namespace Patch
variable (B : Patch f) [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 2) S] (h : B.Smooth)
variable {W E : Type*} [TopologicalSpace W] [TopologicalSpace E]
    (i : C(X,W)) (hi : IsOpenEmbedding i)

include h hi in
theorem open_proj : IsOpenMap (i.comp B.P) :=
  hi.isOpenMap.comp (open_from_cover wrap_quotient.continuous wrap_surj h.space.openMap)

include h hi in
theorem chart_cover : IsCoveringMap (rangeFactorization (i.comp B.P)) := by
  let A := i.comp B.P
  have op : IsOpenMap (rangeFactorization A) := by
    intro U ou
    have eq : rangeFactorization A '' U = Subtype.val ⁻¹' (A '' U) := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,rfl⟩
      · rintro ⟨x,hx,he⟩
        exact ⟨x,hx,Subtype.ext he⟩
    rw [eq]
    exact (B.open_proj h i hi U ou).preimage continuous_subtype_val
  apply covering_of_involution deck deck_involutive deck_free (by unfold deck; fun_prop) _
    (op.isQuotientMap (A.continuous.subtype_mk _) rangeFactorization_surjective)
  intro x y
  rw [Subtype.ext_iff]
  exact hi.injective.eq_iff.trans (B.fibers _ _)

variable (p : C(E,W)) (hp : IsCoveringMap (p : E → W))
    (F : C(S,E)) (hf : (p : E → W) ∘ F = i.comp f)

include h hi in
theorem tube_local : IsLocalHomeomorph (B.tubeLift i p hp F hf) := by
  have la : IsLocalHomeomorph (i.comp B.P) :=
    (B.open_proj h i hi).isOpen_range.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
      (B.chart_cover h i hi).isLocalHomeomorph
  have pe : (p : E → W) ∘ B.tubeLift i p hp F hf = i.comp B.P := funext (B.tube_proj i p hp F hf)
  rw [← pe] at la
  exact la.of_comp hp.isLocalHomeomorph (B.tubeLift i p hp F hf).continuous

include h hi in
theorem tube_component [T2Space W] :
    connectedComponentIn (p ⁻¹' range (i.comp B.P)) (F (B.site 0)) =
      range (B.tubeLift i p hp F hf) := by
  letI := covered_hausdorff hp
  let Q := B.tubeLift i p hp F hf
  let A := i.comp B.P
  let U := p ⁻¹' range A
  have qr : F (B.site 0) ∈ range Q := ⟨base (0,0),B.at_edge i p hp F hf (0,0)⟩
  have sub : range Q ⊆ U := by
    rintro _ ⟨z,rfl⟩
    exact ⟨z,(B.tube_proj i p hp F hf z).symm⟩
  refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
    (B.tube_local h i hi p hp F hf).isOpenMap.isOpen_range
    ⟨_,mem_connectedComponentIn (sub qr),qr⟩ ?_)
    ((isPreconnected_range Q.continuous).subset_connectedComponentIn qr sub)
  rintro y ⟨close,mem⟩
  obtain ⟨z,hz⟩ := connectedComponentIn_subset U _ mem
  by_contra bad
  have diff (z : Chart) : y ≠ Q z := fun he => bad ⟨z,he.symm⟩
  obtain ⟨V,L,ov,ol,yv,zl,dl⟩ := t2_separation (diff z)
  obtain ⟨W',R,ow,or',yw,zr,dr⟩ := t2_separation (diff (deck z))
  let J := Q ⁻¹' L ∩ (Q ∘ deck) ⁻¹' R
  have oj : IsOpen J := (ol.preimage Q.continuous).inter
    (or'.preimage (Q.continuous.comp (by unfold deck; fun_prop)))
  have openA := B.open_proj h i hi J oj
  obtain ⟨_,⟨⟨vv,ww⟩,k,hk,eq⟩,u,rfl⟩ := (mem_closure_iff.mp close) _
    ((ov.inter ow).inter (openA.preimage p.continuous)) ⟨⟨yv,yw⟩,z,⟨zl,zr⟩,hz⟩
  have eu : B.P k = B.P u := hi.injective (eq.trans (B.tube_proj i p hp F hf u))
  rcases (B.fibers _ _).mp eu with rfl | rfl
  · exact disjoint_left.mp dl vv hk.1
  exact disjoint_left.mp dr ww hk.2

include h hi in
theorem tube_embedding [PathConnectedSpace E] {v : E} (α : Path v (F (B.site 0)))
    (nt : B.basedCore i p hp F hf α ∉ pointedSubgroup p v) :
    IsOpenEmbedding (B.tubeLift i p hp F hf) :=
  (B.tube_local h i hi p hp F hf).isOpenEmbedding_of_injective
    (B.chart_injective i p hp F hf α hi.injective nt)

end Patch
end SurfaceConcordance.Band
