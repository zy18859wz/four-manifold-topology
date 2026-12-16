module

public import Brunnian.Partner.Cut
public import Brunnian.Branched.Local
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! # Connectedness of a complement with connected cutting face -/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function

variable {n : ℕ} {A X : Region}

theorem ManifoldDim.locallyPathConnected (m : ManifoldDim n A) :
    LocallyPathConnectedSpace A := by
  refine Branched.locally_path_of_chart (fun x => ?_)
  obtain ⟨U,W,hU,hW,hx,f,hf⟩ := m.2.2 _ x.property
  let l := SmoothCoverOn.asSubtype (X := A) (A := A ∩ U) (U := U)
    inter_subset_left (fun _ hx => ⟨And.intro hx,And.right⟩)
  let r := SmoothCoverOn.asSubtype (X := half n) (A := half n ∩ W) (U := W)
    inter_subset_left (fun _ hx => ⟨And.intro hx,And.right⟩)
  let := (Branched.convex_half n).locallyPathConnectedSpace
  let := (hW.preimage (continuous_subtype_val (p := (· ∈ half n)))).locallyPathConnectedSpace
  refine ⟨_,hU.preimage continuous_subtype_val,hx,?_⟩
  exact ((r.symm.trans hf.homeo.symm).trans l).locallyPathConnectedSpace

theorem body_of_connected (m : ManifoldDim n A) (c : IsConnected A) :
    ∃ B : Body n, B.pts = A := by
  let _ := m.locallyPathConnected
  exact body_of_path m (isPathConnected_iff_pathConnectedSpace.mpr
    (pathConnectedSpace_iff_connectedSpace.mpr (isConnected_iff_connectedSpace.mp c)))

namespace Partner

/-- A separation of the exterior would extend to a separation of X,
since the entire common face is on one side. -/
theorem complement_connected (m : ManifoldDim n X) (c : IsConnected X)
    (sub : A ⊆ X) (ca : IsClosed A) (cb : IsConnected (edge n A)) :
    IsConnected (X \ inside n A) := by
  obtain ⟨O,ho,e⟩ := relative_inside sub m
  have be : edge n A ⊆ X \ inside n A := sdiff_subset_sdiff_left sub
  have outside (x) (h : x ∈ X \ inside n A) : x ∈ Oᶜ :=
    fun he => h.2 (e.ge ⟨h.1,he⟩)
  refine ⟨cb.nonempty.mono be,isPreconnected_closed_iff.mpr ?_⟩
  intro U W hu hw cover he hg
  have aux {U W : Region} (hu : IsClosed U) (hw : IsClosed W)
      (cover : X \ inside n A ⊆ U ∪ W)
      (he : ((X \ inside n A) ∩ U).Nonempty) (hg : ((X \ inside n A) ∩ W).Nonempty)
      (miss : ¬ (edge n A ∩ W).Nonempty) :
      ((X \ inside n A) ∩ (U ∩ W)).Nonempty := by
    have cov : X ⊆ (U ∪ A) ∪ (W ∩ Oᶜ) := by
      intro x hx
      by_cases h : x ∈ inside n A
      · exact Or.inl (Or.inr h.1)
      · exact (cover ⟨hx,h⟩).imp Or.inl (fun k => ⟨k,outside _ ⟨hx,h⟩⟩)
    have n₁ : (X ∩ (U ∪ A)).Nonempty := he.mono (inter_subset_inter sdiff_subset subset_union_left)
    have n₂ : (X ∩ (W ∩ Oᶜ)).Nonempty := by
      apply hg.mono
      intro z hz
      exact ⟨hz.1.1,hz.2,outside _ hz.1⟩
    obtain ⟨y,hy,hya,hyW,hyO⟩ := isPreconnected_closed_iff.mp c.isPreconnected _ _
      (hu.union ca) (hw.inter ho.isClosed_compl) cov n₁ n₂
    have h : y ∉ inside n A := fun z => hyO (e.le z).2
    exact ⟨y,⟨hy,h⟩,hya.resolve_right (fun ha => miss ⟨y,⟨ha,h⟩,hyW⟩),hyW⟩
  by_cases h : (edge n A ∩ W).Nonempty
  · by_cases g : (edge n A ∩ U).Nonempty
    · exact (isPreconnected_closed_iff.mp cb.isPreconnected U W hu hw (be.trans cover)
        g h).mono (inter_subset_inter be Subset.rfl)
    · rw [inter_comm U W]
      exact aux hw hu (by rw [union_comm]; exact cover) hg he g
  · exact aux hu hw cover he hg h

end Partner

open Partner

theorem standard_excision_cut {A X : Four} (a : Emb A X) (c : A.Compact)
    (sub : MapsTo a.f A.pts (int4 X.pts)) (bc : IsConnected (bd4 A.pts)) :
    ∃ B : Four, B.pts = X.pts \ a.f '' int4 A.pts ∧
      int4 B.pts ⊆ int4 X.pts \ a.f '' A.pts := by
  have d := a.emb.onto_image
  have m := d.manifoldDim A.manifold
  have ca := (c.image_of_continuousOn a.emb.smooth.continuousOn).isClosed
  have b : IsConnected (edge 4 (a.f '' A.pts)) := by
    rw [← d.image_edge]
    exact bc.image a.f (a.emb.smooth.continuousOn.mono edge_subset)
  have h := complement_connected X.manifold X.isConnected a.emb.maps.image_subset ca b
  obtain ⟨B,hB⟩ := body_of_connected (complement X.manifold m ca sub.image_subset).1 h
  exact ⟨B,hB.trans (congrArg (X.pts \ ·) (d.image_inside 4).symm),
    by rw [hB]; exact (complement_interior X.manifold m ca sub.image_subset).le⟩

end Brunnian
