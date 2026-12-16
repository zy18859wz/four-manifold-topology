module

public import Brunnian.Branched.PieceSmooth

/-!
# Simultaneous collar matching

The regularity and coordinate conditions in `MatchCollars` follow from
cutting out embedded submanifolds, smooth extension across boundary and
the relative collar theorem for a single boundary-fixing germ. The
index map between the two families need not be injective.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Function Set Filter Topology

theorem matchCollars (c : Basis.CutInterior) (A : AcrossBoundary) (B : BoundaryGerm) :
    MatchCollars := by
  intro X Y hx hy H K hm hc hK hk ι κ _ _ u v t r f hf a g hg hp
  have h₁ (i : ι) (z : V) (hz : z ∈ bd4 H) :
      NearDiff f (X.pts \ u i '' int4 H) (Y.pts \ v (a i) '' int4 H) (u i z) := by
    have h := exterior_on_tube t hc i hz.1
    have h' : u i z ∉ u i '' int4 H := by
      rintro ⟨x,hx,e⟩
      exact hz.2 ((t.emb i).inj hx.1 hz.1 e ▸ hx)
    have h₀ : u i z ∈ drill H X.pts u := h.self_of_nhds.mp ⟨t.maps i hz.1,h'⟩
    refine (NearDiff.of_local hf h₀).change h ?_
    rw [hp i z hz]
    exact exterior_on_tube r hc (a i) ((hg i).maps hz.1)
  choose e F hd hfix hnear using fun i =>
    straighten c A B hx hy hm hc hK hk (t.emb i) (r.emb (a i)) (hg i) (h₁ i) (hp i)
  let s (i : ι) := u i ∘ e i
  let w (i : ι) := v (a i) ∘ g i
  obtain ⟨hs,hD⟩ := rechart t hd
  have hs₀ (i : ι) (z : V) (hz : z ∈ bd4 H) : s i z = u i z :=
    congrArg (u i) (hfix i hz)
  obtain ⟨q,he,hq⟩ := piece_paste hs hc (b := w) (f := f)
    (fun i z hz => (congrArg f (hs₀ i z hz)).trans (hp i z hz))
  have h₂ (i : ι) (z : V) (hz : z ∈ bd4 H) : NearDiff q X.pts Y.pts (s i z) := by
    obtain ⟨hF,ha,hb⟩ := hnear i z hz
    refine seam_near hs hc i hz he (hq i) (F := F i) (b := w) ?_ ?_ hb
    · change NearDiff (F i) X.pts Y.pts (s i z)
      rw [hs₀ i z hz]
      exact hF
    · change F i =ᶠ[𝓝[drill H X.pts s] (s i z)] f
      rw [hs₀ i z hz]
      change drill H X.pts s = drill H X.pts u at hD
      rw [hD]
      exact ha.filter_mono (nhdsWithin_mono _ (fun _ h =>
        ⟨drill_subset h,(mem_drill.mp h).2 i⟩))
  have hf' : LocalDiffOn f (drill H X.pts s) (drill H Y.pts v) := hD.symm ▸ hf
  exact ⟨q,e,fun i => ⟨hd i,hfix i⟩,hD ▸ he,hq,
    regularity (a := a) hx hc hK hk hs r hf' hg he hq h₂⟩

end Brunnian.Branched
