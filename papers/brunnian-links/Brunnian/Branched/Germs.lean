module

public import Brunnian.Branched.Glue
public import Brunnian.Partner.Openness

/-!
# Germs of local diffeomorphisms

All neighborhoods here use the subspace topology. In particular the
source or target of a germ may be a boundary face, a manifold with
boundary, or the ambient manifold on both sides of the face.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Function Set Filter Topology

variable {X Y Z A B : Region} {x : V} {f g : V → V}

theorem open_near {p : V → Prop} (h : ∀ᶠ y in 𝓝[X] x, p y) :
    ∃ U : Region, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ X ∩ U, p y := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  exact ⟨U,ho,hx,fun _ hy => hU hy.2 hy.1⟩

theorem closed_face (hm : ManifoldDim 4 X) (hc : IsCompact X) : IsCompact (bd4 X) := by
  obtain ⟨U,hU,he⟩ := Partner.relative_inside (X := X) Subset.rfl hm
  change IsCompact (X \ inside 4 X)
  rw [he,sdiff_self_inter]
  exact hc.diff hU

/-- A local diffeomorphism germ at a point of its source. -/
def NearDiff (f : V → V) (X Y : Region) (x : V) : Prop :=
  ∃ U W : Region, IsOpen U ∧ IsOpen W ∧ x ∈ X ∩ U ∧ IsDiff f (X ∩ U) (Y ∩ W)

namespace NearDiff

theorem of_local (hf : LocalDiffOn f X Y) (hx : x ∈ X) : NearDiff f X Y x := by
  obtain ⟨U,W,hU,hW,hxU,h⟩ := hf x hx
  exact ⟨U,W,hU,hW,⟨hx,hxU⟩,h⟩

theorem of_diff (hf : IsDiff f X Y) (hx : x ∈ X) : NearDiff f X Y x :=
  of_local (.of_diff hf) hx

theorem localDiff (h : ∀ z ∈ X, NearDiff f X Y z) : LocalDiffOn f X Y := by
  intro z hz
  obtain ⟨U,W,hU,hW,hzU,hf⟩ := h z hz
  exact ⟨U,W,hU,hW,hzU.2,hf⟩

theorem mem (h : NearDiff f X Y x) : x ∈ X ∧ f x ∈ Y := by
  obtain ⟨_,_,_,_,hx,hf⟩ := h
  exact ⟨hx.1,(hf.maps hx).1⟩

theorem tendsto (h : NearDiff f X Y x) : Tendsto f (𝓝[X] x) (𝓝[Y] (f x)) := by
  obtain ⟨U,W,hU,_,hx,hf⟩ := h
  have t := (hf.smooth.continuousOn _ hx).tendsto_nhdsWithin hf.maps
  rw [inter_comm X U,nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx.2))] at t
  exact t.mono_right (nhdsWithin_mono _ inter_subset_left)

theorem comp (hg : NearDiff g Y Z (f x)) (hf : NearDiff f X Y x) :
    NearDiff (g ∘ f) X Z x := by
  obtain ⟨U,W,hU,hW,hxU,he⟩ := hf
  obtain ⟨R,S,hR,hS,hxR,hg'⟩ := hg
  obtain ⟨A,hA,ha,hf'⟩ := he.pre_open hR
  obtain ⟨B,hB,hg''⟩ := hg'.post_open hW
  have hxA := ha.ge ⟨hxU,hxR.2⟩
  rw [inter_right_comm] at hg''
  refine ⟨U ∩ A,S ∩ B,hU.inter hA,hS.inter hB,⟨hxU.1,hxU.2,hxA.2⟩,?_⟩
  rw [← inter_assoc,← inter_assoc]
  exact hg''.comp hf'

theorem congr (h : NearDiff f X Y x) (he : g =ᶠ[𝓝[X] x] f) :
    NearDiff g X Y x := by
  obtain ⟨U,W,hU,hW,hx,hf⟩ := h
  obtain ⟨R,hR,hxR,hg⟩ := open_near he
  obtain ⟨S,hS,hs⟩ := hf.post_open hR
  refine ⟨U ∩ R,W ∩ S,hU.inter hR,hW.inter hS,⟨hx.1,hx.2,hxR⟩,?_⟩
  rw [← inter_assoc,← inter_assoc]
  exact hs.congr (fun _ hy => hg _ ⟨hy.1.1,hy.2⟩)

/-- The germ is unchanged when the two underlying subsets coincide near
the relevant source and target points. -/
theorem change (h : NearDiff f X Y x)
    (ha : ∀ᶠ z in 𝓝 x, z ∈ A ↔ z ∈ X) (hb : ∀ᶠ z in 𝓝 (f x), z ∈ B ↔ z ∈ Y) :
    NearDiff f A B x := by
  obtain ⟨U,W,hU,hW,hx,hf⟩ := h
  obtain ⟨R,hr,hR,hxR⟩ := mem_nhds_iff.mp ha
  obtain ⟨S,hs,hS,hxS⟩ := mem_nhds_iff.mp hb
  obtain ⟨L,hL,he⟩ := hf.post_open hR
  obtain ⟨K,hK,heq,hf'⟩ := he.pre_open hS
  have hxK := (heq.ge ⟨⟨hx,hxR⟩,hxS⟩).2
  have ea : A ∩ ((U ∩ R) ∩ K) = ((X ∩ U) ∩ R) ∩ K := by
    ext z
    exact ⟨fun h => ⟨⟨⟨(hr h.2.1.2).mp h.1,h.2.1.1⟩,h.2.1.2⟩,h.2.2⟩,
      fun h => ⟨(hr h.1.2).mpr h.1.1.1,⟨h.1.1.2,h.1.2⟩,h.2⟩⟩
  have eb : B ∩ ((W ∩ L) ∩ S) = ((Y ∩ W) ∩ L) ∩ S := by
    ext z
    exact ⟨fun h => ⟨⟨⟨(hs h.2.2).mp h.1,h.2.1.1⟩,h.2.1.2⟩,h.2.2⟩,
      fun h => ⟨(hs h.2).mpr h.1.1.1,⟨h.1.1.2,h.1.2⟩,h.2⟩⟩
  exact ⟨_,_,(hU.inter hR).inter hK,(hW.inter hL).inter hS,
    ea.ge ⟨⟨hx,hxR⟩,hxK⟩,by rw [ea,eb]; exact hf'⟩

/-- To restrict a diffeomorphism germ one checks that the two smaller
subsets correspond near the point. -/
theorem restrict (h : NearDiff f X Y x) (ha : A ⊆ X) (hb : B ⊆ Y) (hx : x ∈ A)
    (hs : ∀ᶠ z in 𝓝[X] x, z ∈ A ↔ f z ∈ B) :
    NearDiff f A B x := by
  obtain ⟨U,W,hU,hW,hxU,hf⟩ := h
  obtain ⟨R,hR,hxR,he⟩ := open_near hs
  obtain ⟨S,hS,hf'⟩ := hf.post_open hR
  refine ⟨U ∩ R,W ∩ S,hU.inter hR,hW.inter hS,⟨hx,hxU.2,hxR⟩,
    hf'.toIsEmb.on_image (fun _ hz => ⟨⟨ha hz.1,hz.2.1⟩,hz.2.2⟩) ?_⟩
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hm := hf'.maps ⟨⟨ha hz.1,hz.2.1⟩,hz.2.2⟩
    exact ⟨(he _ ⟨ha hz.1,hz.2.2⟩).mp hz.1,hm.1.2,hm.2⟩
  · intro hy
    obtain ⟨z,hz,rfl⟩ := hf'.onto ⟨⟨hb hy.1,hy.2.1⟩,hy.2.2⟩
    exact ⟨z,⟨(he _ ⟨hz.1.1,hz.2⟩).mpr hy.1,hz.1.2,hz.2⟩,rfl⟩

theorem interior (h : NearDiff f X Y x) (hx : x ∈ int4 X) : f x ∈ int4 Y := by
  obtain ⟨U,W,hU,hW,hxU,hf⟩ := h
  have hi : x ∈ int4 (X ∩ U) := Partner.inside_of_agree hx hU hxU.2
    (by rw [inter_assoc,inter_self])
  have he := (hf.image_inside 4).le (mem_image_of_mem f hi)
  exact Partner.inside_of_agree he hW (hf.maps hxU).2 (by rw [inter_assoc,inter_self])

/-- A full germ and a germ on a subset determine a saturated subset
after shrinking the neighborhood. -/
theorem saturates (h : NearDiff f X Y x) (ha : A ⊆ X) (h' : NearDiff f A B x) :
    ∀ᶠ z in 𝓝[X] x, z ∈ A ↔ f z ∈ B := by
  have ht := h.tendsto.mono_right nhdsWithin_le_nhds
  obtain ⟨U,W,hU,_,hxU,hf⟩ := h
  obtain ⟨R,S,hR,hS,hxR,hg⟩ := h'
  obtain ⟨T,hT,hd⟩ := hg.post_open hU
  have hx := hd.maps ⟨hxR,hxU.2⟩
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU.2),
    mem_nhdsWithin_of_mem_nhds (hR.mem_nhds hxR.2),
    ht (hS.mem_nhds hx.1.2),ht (hT.mem_nhds hx.2)] with z hz hU' hR' hS' hT'
  constructor
  · exact fun h => (hg.maps ⟨h,hR'⟩).1
  · intro hb
    obtain ⟨w,hw,he⟩ := hd.onto ⟨⟨hb,hS'⟩,hT'⟩
    exact hf.inj ⟨ha hw.1.1,hw.2⟩ ⟨hz,hU'⟩ he ▸ hw.1.1

end NearDiff
end Brunnian.Branched
