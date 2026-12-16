module

public import Brunnian.Branched.PasteSeams

/-! # Smoothness on the pasted pieces and away from the exceptional set -/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Function Set Filter Topology

variable {H K : Region} {X Y : Four} {z : V} {u v f g q : V → V}

theorem smooth_piece (hu : IsEmb u H (int4 X.pts)) (hv : IsEmb v H (int4 Y.pts))
    (hg : PieceMap H K g) (he : ∀ z ∈ H, q (u z) = v (g z)) : SmoothOn q (u '' H) := by
  obtain ⟨l,hl,_,hr⟩ := hu.onto_image.inverse_exists
  refine ((hv.smooth.comp hg.smooth hg.maps).comp hl.smooth hl.maps).congr ?_
  intro x hx
  exact (congrArg q (hr hx)).symm.trans (he _ (hl.maps hx))

theorem away_closed {A B : Region} {x : V} (hb : IsClosed B) (hx : x ∉ B) :
    ∀ᶠ z in 𝓝 x, z ∈ A \ B ↔ z ∈ A := by
  filter_upwards [hb.isOpen_compl.mem_nhds hx] with z hz
  exact ⟨And.left,fun ha => ⟨ha,hz⟩⟩

theorem inner_near (hu : IsEmb u H (int4 X.pts)) (hv : IsEmb v H (int4 Y.pts))
    (hK : IsCompact K) (hg : PieceMap H K g) (he : ∀ z ∈ H, q (u z) = v (g z))
    (hz : z ∈ int4 H) (ho : z ∉ K) : NearDiff q X.pts Y.pts (u z) := by
  obtain ⟨l,hl,hl',hr⟩ := hu.onto_image.inverse_exists
  have h₁ : NearDiff g H H z := (NearDiff.of_local hg.localDiff ⟨hz.1,ho⟩).change
    ((away_closed (A := H) hK.isClosed ho).mono (fun _ h => h.symm))
    ((away_closed (A := H) hK.isClosed (hg.localDiff.maps ⟨hz.1,ho⟩).2).mono (fun _ h => h.symm))
  have h₂ : NearDiff (v ∘ g) H (v '' H) (l (u z)) := by
    rw [hl' hz.1]
    exact (NearDiff.of_diff hv.onto_image h₁.mem.2).comp h₁
  have h₃ : NearDiff q (u '' H) (v '' H) (u z) := by
    refine (h₂.comp (.of_diff hl (mem_image_of_mem u hz.1))).congr ?_
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact (congrArg q (hr hx)).symm.trans (he _ (hl.maps hx))
  have hi := (hu.onto_image.image_inside 4).le (mem_image_of_mem u hz)
  exact h₃.change (interior_agreement (hu.maps.image_subset.trans inside_subset) X.manifold hi)
    (interior_agreement (hv.maps.image_subset.trans inside_subset) Y.manifold (h₃.interior hi))

variable {ι κ : Type} [Finite ι] [Finite κ] {a : ι → κ}
  {s : ι → V → V} {t : κ → V → V} {w : ι → V → V}

theorem regularity (hX : X.Closed) (hc : IsCompact H) (hK : IsCompact K) (hk : K ⊆ int4 H)
    (hs : Tubes H X.pts s) (ht : Tubes H Y.pts t)
    (hf : LocalDiffOn f (drill H X.pts s) (drill H Y.pts t))
    (hw : ∀ i, PieceMap H K (w i))
    (he : EqOn q f (drill H X.pts s)) (hp : ∀ i z, z ∈ H → q (s i z) = t (a i) (w i z))
    (hface : ∀ i z, z ∈ bd4 H → NearDiff q X.pts Y.pts (s i z)) :
    SmoothOn q X.pts ∧ LocalDiffOn q (X.pts \ locus s K) (Y.pts \ locus t K) := by
  have hsub := hk.trans (show int4 H ⊆ H from inside_subset)
  have hn (x : V) (hx : x ∈ X.pts \ locus s K) : NearDiff q X.pts Y.pts x := by
    by_cases h : x ∈ locus s H
    · obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp h
      by_cases hi : z ∈ int4 H
      · exact inner_near (hs.emb i) (ht.emb (a i)) hK (hw i) (hp i) hi
          (fun ha => hx.2 (mem_iUnion.mpr ⟨i,z,ha,rfl⟩))
      exact hface i z ⟨hz,hi⟩
    exact away_near hs hc hX hf he hx.1 h
  constructor
  · apply SmoothOn.of_local
    intro x hx
    by_cases h : x ∈ locus s K
    · obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp h
      have hi := ((hs.emb i).onto_image.image_inside 4).le (mem_image_of_mem (s i) (hk hz))
      obtain ⟨U,hU,hzU,heq,_⟩ := Partner.local_inside (hs.maps i).image_subset X.manifold hi
      exact ⟨U,hU,hzU,(smooth_piece (hs.emb i) (ht.emb (a i)) (hw i) (hp i)).mono
        (heq.le.trans inter_subset_left)⟩
    obtain ⟨U,_,hU,_,hxU,hd⟩ := hn x ⟨hx,h⟩
    exact ⟨U,hU,hxU.2,hd.smooth⟩
  · have hm : MapsTo q (drill H X.pts s) (drill H Y.pts t) :=
      fun _ hx => (he hx).symm ▸ hf.maps hx
    obtain ⟨_,ha,_⟩ := saturation hs ht hk hm a w hw hp
    refine NearDiff.localDiff (fun x hx => ?_)
    exact (hn x hx).change (away_closed (compact_locus hs hsub hK).isClosed hx.2)
      (away_closed (compact_locus ht hsub hK).isClosed (fun h => hx.2 ((ha x hx.1).mp h)))

end Brunnian.Branched
