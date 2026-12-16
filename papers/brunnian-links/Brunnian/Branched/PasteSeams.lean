module

public import Brunnian.Branched.Straighten

/-! # Pasting the outside map and checking its germs on the seam -/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Function Set Filter Topology

variable {ι κ : Type} {H X Y : Region} {u : ι → V → V}
    {f q F : V → V} {b : ι → V → V}

theorem piece_paste (t : Tubes H X u) (hc : IsCompact H)
    (he : ∀ i z, z ∈ bd4 H → f (u i z) = b i z) :
    ∃ q, EqOn q f (drill H X u) ∧ ∀ i z, z ∈ H → q (u i z) = b i z := by
  choose r _ hr _ using fun i => (t.emb i).onto_image.inverse_exists
  obtain ⟨l,hl⟩ := (t.pieces hc).paste (fun i => b i ∘ r i)
  have h₁ (i) (z) (hz : z ∈ H) : l (u i z) = b i z :=
    (hl i ⟨z,hz,rfl⟩).trans (congrArg (b i) (hr i hz))
  have h₂ : EqOn l f ((⋃ i, u i '' H) ∩ drill H X u) := by
    rintro x ⟨hi,hx⟩
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hi
    have hm : z ∈ bd4 H := ⟨hz,fun h => (mem_drill.mp hx).2 i ⟨z,h,rfl⟩⟩
    exact (h₁ i z hz).trans (he i z hm).symm
  obtain ⟨q,hq,he'⟩ := paste_eqOn h₂
  exact ⟨q,he',fun i z hz => (hq (mem_iUnion.mpr ⟨i,z,hz,rfl⟩)).trans (h₁ i z hz)⟩

theorem seam_near [Finite ι] (t : Tubes H X u) (hc : IsCompact H) (i : ι) {z : V}
    (hz : z ∈ bd4 H) (hf : EqOn q f (drill H X u)) (hp : ∀ z ∈ H, q (u i z) = b i z)
    (hF : NearDiff F X Y (u i z)) (ha : F =ᶠ[𝓝[drill H X u] (u i z)] f)
    (hb : F ∘ u i =ᶠ[𝓝[H] z] b i) :
    NearDiff q X Y (u i z) := by
  obtain ⟨r,hr,hrl,hrr⟩ := (t.emb i).onto_image.inverse_exists
  have ht : Tendsto r (𝓝[u i '' H] (u i z)) (𝓝[H] z) := by
    have h := (NearDiff.of_diff hr (mem_image_of_mem (u i) hz.1)).tendsto
    rwa [hrl hz.1] at h
  have hin : q =ᶠ[𝓝[u i '' H] (u i z)] F := by
    filter_upwards [eventually_mem_nhdsWithin,ht.eventually hb] with x hx he
    have h' : q (u i (r x)) = F (u i (r x)) := (hp _ (hr.maps hx)).trans he.symm
    rwa [hrr hx] at h'
  refine hF.congr ?_
  rw [EventuallyEq,eventually_nhdsWithin_iff] at ha hin ⊢
  filter_upwards [exterior_on_tube t hc i hz.1,ha,hin] with x he ho hi hx
  by_cases h : x ∈ u i '' int4 H
  · exact hi (image_mono inside_subset h)
  have hd := he.mp ⟨hx,h⟩
  exact (hf hd).trans (ho hd).symm

theorem interior_agreement {A : Region} {x : V} (ha : A ⊆ X)
    (hm : ManifoldDim 4 X) (hx : x ∈ int4 A) :
    ∀ᶠ z in 𝓝 x, z ∈ X ↔ z ∈ A := by
  obtain ⟨U,hU,hxU,he,_⟩ := Partner.local_inside ha hm hx
  filter_upwards [hU.mem_nhds hxU] with z hz
  exact ⟨fun h => (he.le ⟨h,hz⟩).1,fun h => ha h⟩

theorem away_near {A B : Four} [Finite ι] {v : κ → V → V}
    (t : Tubes H A.pts u) (hc : IsCompact H) (hA : A.Closed)
    (hf : LocalDiffOn f (drill H A.pts u) (drill H B.pts v))
    (he : EqOn q f (drill H A.pts u)) {x : V} (hx : x ∈ A.pts) (ha : x ∉ locus u H) :
    NearDiff q A.pts B.pts x := by
  have h₁ : x ∈ int4 (drill H A.pts u) := by
    refine Partner.inside_of_agree (show x ∈ int4 A.pts from (Basis.closed_int hA).ge hx)
      (t.pieces hc).total.isClosed.isOpen_compl ha ?_
    refine Subset.antisymm (inter_subset_inter_left _ drill_subset) (fun _ h => ⟨⟨h.1,?_⟩,h.2⟩)
    exact fun hi => h.2 ((iUnion_mono fun _ => image_mono inside_subset) hi)
  have h₂ := (NearDiff.of_local hf h₁.1).congr
    (show q =ᶠ[𝓝[drill H A.pts u] x] f from he.eventuallyEq.filter_mono inf_le_right)
  exact h₂.change (interior_agreement drill_subset A.manifold h₁)
    (interior_agreement drill_subset B.manifold (h₂.interior h₁))

end Brunnian.Branched
