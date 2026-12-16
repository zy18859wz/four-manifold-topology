module

public import Brunnian.Branched.Monodromy
public import Brunnian.Branched.SmoothLift
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Local path connectedness and continuous lifts in the embedded model

The coordinate half-space is convex. Transport of its local path
connectedness through the given open charts supplies the hypothesis of
Mathlib's covering-space lifting criterion, including at boundary points.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Filter Topology

namespace Branched

theorem convex_half (n : ℕ) : Convex ℝ (half n) := by
  intro x hx y hy a b ha hb _
  constructor
  · intro j hj
    simp [Pi.add_apply,Pi.smul_apply,hx.1 j hj,hy.1 j hj]
  · exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)

theorem locally_path_of_chart {X : Type} [TopologicalSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ LocallyPathConnectedSpace U) :
    LocallyPathConnectedSpace X := by
  constructor
  intro x
  rw [hasBasis_self]
  intro S hS
  obtain ⟨U,hU,hx,hl⟩ := h x
  let z : U := ⟨x,hx⟩
  have hz : Subtype.val ⁻¹' S ∈ 𝓝 z := continuous_subtype_val.continuousAt hS
  obtain ⟨A,⟨ha,hz',hc⟩,hs⟩ := (isOpen_isPathConnected_basis z).mem_iff.mp hz
  exact ⟨Subtype.val '' A,(hU.isOpenEmbedding_subtypeVal.isOpenMap A ha).mem_nhds
    ⟨z,hz',rfl⟩,hc.image continuous_subtype_val,image_subset_iff.mpr hs⟩

end Branched

theorem Body.locallyPathConnected {n : ℕ} (A : Body n) :
    LocallyPathConnectedSpace A.pts := by
  refine Branched.locally_path_of_chart (fun x => ?_)
  obtain ⟨U,W,hU,hW,hx,f,hf⟩ := A.manifold.2.2 _ x.property
  let l := SmoothCoverOn.asSubtype (X := A.pts) (A := A.pts ∩ U) (U := U)
    inter_subset_left (fun _ hx => ⟨And.intro hx,And.right⟩)
  let r := SmoothCoverOn.asSubtype (X := half n) (A := half n ∩ W) (U := W)
    inter_subset_left (fun _ hx => ⟨And.intro hx,And.right⟩)
  let := (Branched.convex_half n).locallyPathConnectedSpace
  let := (hW.preimage (continuous_subtype_val (p := (· ∈ half n)))).locallyPathConnectedSpace
  refine ⟨_,hU.preimage continuous_subtype_val,hx,?_⟩
  exact ((r.symm.trans hf.homeo.symm).trans l).locallyPathConnectedSpace

variable {n m : ℕ} {A : Body n} {B : Body m} {f : V → V} {φ : A.π →* B.π}

theorem Induces.maps (h : Induces A B f φ) : MapsTo f A.pts B.pts := by
  obtain ⟨F,hF,_⟩ := h
  intro x hx
  rw [← hF ⟨x,hx⟩]
  exact (F _).property

theorem Induces.continuousOn (h : Induces A B f φ) : ContinuousOn f A.pts := by
  obtain ⟨F,hF,_⟩ := h
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_subtype_val.comp F.continuous).congr hF

def Branched.ambient {S T : Region} (F : C(S,T)) (x : V) : V := by
  classical
  exact if h : x ∈ S then (F ⟨x,h⟩).val else x

@[simp] theorem Branched.ambient_apply {S T : Region} (F : C(S,T)) (x : S) :
    Branched.ambient F x.val = (F x).val := by simp [Branched.ambient,x.property]

theorem IsEmb.of_lift {p l : V → V} {X Y Z : Region}
    (ht : LocalDiffOn p Y Z) (hf : IsEmb f X Z)
    (hm : MapsTo l X Y) (hc : ContinuousOn l X) (he : EqOn (p ∘ l) f X) :
    IsEmb l X Y := by
  obtain ⟨g,hgf,hg⟩ := hf.inverse
  refine ⟨hm,ht.smooth_lift hm hc (hf.smooth.congr he),g ∘ p,?_,
    hg.comp (ht.smooth.mono hm.image_subset) ?_⟩
  · exact fun _ hx => (congrArg g (he hx)).trans (hgf hx)
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,(he hx).symm⟩

end Brunnian
