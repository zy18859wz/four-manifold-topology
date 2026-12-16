module

public import Brunnian.AtlasSpectrum.Definition

/-!
# Comparison of the framed surgeries

The product coordinates stay fixed on the whole seam. In particular
the comparison retains the framing, including when the inverse of
a realization has arbitrary values away from its image.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function Topology TopologicalSpace

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas 4 E} {B : Atlas 4 F}

theorem Atlas.Embedding.isEmbedding {f : E → F} (hf : A.Embedding B f univ univ) :
    IsEmbedding f := by
  obtain ⟨g,hg,hs⟩ := hf.inverse
  let e : PartialHomeomorph E F := {
    toFun := f
    invFun := g
    source := univ
    target := f '' univ
    map_source' := mapsTo_image _ _
    map_target' := mapsTo_univ _ _
    left_inv' := hg
    right_inv' := by
      rintro _ ⟨x,hx,rfl⟩
      exact congrArg f (hg hx)
    continuousOn_toFun := hf.smooth.1
    continuousOn_invFun := hs.1 }
  exact e.isEmbedding rfl

/-- The embedding in the success condition supplies the topological
hypotheses needed to realize the surgery result. -/
theorem Atlas.FaithfulEmbedding.realization [ConnectedSpace E]
    (h : A.FaithfulEmbedding) (W : Whitney) : Nonempty (Realization A) := by
  obtain ⟨_,J,f,_,hf,_⟩ := h
  let _ := hf.isEmbedding.t2Space
  let _ := hf.isEmbedding.isInducing.secondCountableTopology
  let _ := A.path
  exact Realization.exists_of_whitney W le_rfl A

namespace Realization

variable (P : Realization A) (Q : Realization B)
    {R : Region} {u : V → E} {v : V → F} {r : E → F} {a b g : V → V}

def decode : V → E := by
  let _ := P.nonempty
  exact invFun P.point

@[simp] theorem decode_point (x : E) : P.decode (P.point x) = x := by
  let _ := P.nonempty
  exact leftInverse_invFun P.inj x

theorem point_decode {y : V} (hy : y ∈ P.body.pts) : P.point (P.decode y) = y := by
  obtain ⟨x,_,rfl⟩ := P.full.ge hy
  rw [P.decode_point]

theorem tube_iff (hR : ∃ M : Four, M.pts = R) (h : ∀ z ∈ R, a z = P.point (u z)) :
    A.Tube R u ↔ IsEmb a R (int4 P.body.pts) := by
  have test (M : Four) (e : M.pts = R) :
      (Atlas.native M).Embedding A (fun z : M.pts => u z.val) univ A.interior ↔
        IsEmb a R (int4 P.body.pts) := by
    have k := (native M).emb_iff P (f := fun z : M.pts => u z.val)
      (s := univ) (t := A.interior) (a := a) (fun z _ => h _ (e.le z.property))
    rw [(native M).full,P.interior] at k
    change _ ↔ IsEmb a M.pts _ at k
    rw [← e]
    exact k
  obtain ⟨M,e⟩ := hR
  exact ⟨fun ⟨N,f,w⟩ => (test N f).mp w,fun w => ⟨M,e,(test M e).mpr w⟩⟩

theorem outside_image (h : ∀ z ∈ R, a z = P.point (u z)) :
    P.point '' (u '' int4 R)ᶜ = P.body.pts \ a '' int4 R := by
  have he : P.point '' (u '' int4 R) = a '' int4 R := by
    rw [← image_comp]
    exact image_congr (fun _ hz => (h _ (inside_subset hz)).symm)
  rw [← he,← P.full,← (P.inj.injOn (s := univ)).image_sdiff_subset (subset_univ _)]
  congr 1
  ext x
  exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩

theorem surgery_express (s : A.Surgery B u v r) :
    Brunnian.Surgery P.body.pts Q.body.pts (P.point ∘ u) (Q.point ∘ v) (P.express Q r) := by
  have ho := (P.tube_iff model_handle (u := u) (a := P.point ∘ u) (fun _ _ => rfl)).mp s.old
  have hn := (Q.tube_iff model_cap (u := v) (a := Q.point ∘ v) (fun _ _ => rfl)).mp s.new
  refine ⟨⟨fun _ => ho,fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩,
    ⟨fun _ => hn,fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩,?_,?_⟩
  · have hd := (P.diff_iff Q (fun x _ => P.express_apply Q r x)).mp s.outside
    rw [P.outside_image (a := P.point ∘ u) (fun _ _ => rfl),
      Q.outside_image (a := Q.point ∘ v) (fun _ _ => rfl)] at hd
    rw [drill_single,drill_single]
    exact hd
  · intro _ z hz
    rw [comp_apply,P.express_apply,s.seamEq _ hz]
    rfl

theorem surgery_recover (s : Brunnian.Surgery P.body.pts Q.body.pts a b g) :
    A.Surgery B (P.decode ∘ a) (Q.decode ∘ b) (Q.decode ∘ g ∘ P.point) := by
  have ha (z : V) (hz : z ∈ handle) : a z = P.point ((P.decode ∘ a) z) :=
    (P.point_decode (inside_subset (s.emb.maps hz))).symm
  have hb (z : V) (hz : z ∈ cap) : b z = Q.point ((Q.decode ∘ b) z) :=
    (Q.point_decode (inside_subset (s.beltTube.maps hz))).symm
  refine ⟨(P.tube_iff model_handle ha).mpr s.emb,(Q.tube_iff model_cap hb).mpr s.beltTube,?_,?_⟩
  · have hd := s.outside
    rw [← P.outside_image ha,← Q.outside_image hb] at hd
    apply (P.diff_iff Q (a := g) ?_).mpr hd
    intro x hx
    have hy := hd.maps (mem_image_of_mem _ hx)
    rw [Q.outside_image hb] at hy
    exact (Q.point_decode hy.1).symm
  · intro z hz
    rw [comp_apply,comp_apply,comp_apply,P.point_decode
      (inside_subset (s.emb.maps (KnotUnits.seam_subset_handle hz))),s.seamEq () _ hz]
    rfl

end Realization
end Brunnian.Classifying
