module

public import Brunnian.Atlas.Transfer
public import Brunnian.Geometry.Transport

/-!
# Smooth tracks in product charts

The time coordinate stays in the closed unit interval. Each product
chart is tested by local smooth extension in `ℝ × V`, including at
corners. A realization preserves and reflects this joint smoothness.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function Topology

variable {n m : ℕ} {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

namespace Atlas

def trackSource (A : Atlas n E) (i : E) : Set (Times × E) :=
  Prod.snd ⁻¹' (A.chart i).source

def trackCoord (A : Atlas n E) (i : E) : Times × E → ℝ × V :=
  Prod.map Subtype.val (A.coord i)

def trackOverlap (A : Atlas n E) (B : Atlas m F) (f : Times × E → Times × F)
    (i : E) (j : F) : Set (Times × E) :=
  A.trackSource i ∩ f ⁻¹' B.trackSource j

/-- The time variable and the spatial variables vary together in each chart. -/
def SmoothTrack (A : Atlas n E) (B : Atlas m F) (f : Times × E → Times × F) : Prop :=
  Continuous f ∧ ∀ i j, ∃ g : ℝ × V → ℝ × V,
    SmoothOn g (A.trackCoord i '' A.trackOverlap B f i j) ∧
    ∀ z ∈ A.trackOverlap B f i j, g (A.trackCoord i z) = B.trackCoord j (f z)

/-- A level-preserving track, topological for false and smooth for true. -/
structure TrackMap (A : Atlas n E) (s : Bool) (f : Times × E → Times × E) : Prop where
  level : ∀ z, (f z).1 = z.1
  continuous : Continuous f
  smooth : s = true → A.SmoothTrack A f

theorem trackSource_open (A : Atlas n E) (i : E) : IsOpen (A.trackSource i) :=
  (A.chart i).open_source.preimage continuous_snd

theorem trackOverlap_open (A : Atlas n E) (B : Atlas m F) {f : Times × E → Times × F}
    (hf : Continuous f) (i : E) (j : F) : IsOpen (A.trackOverlap B f i j) :=
  (A.trackSource_open i).inter ((B.trackSource_open j).preimage hf)

end Atlas

namespace Realization
variable {A : Atlas n E} {B : Atlas m F} (P : Realization A) (Q : Realization B)
    {f : Times × E → Times × F} {a : ℝ × V → ℝ × V}

def trackPoint : Times × E → ℝ × V := Prod.map Subtype.val P.point

theorem track_embedding : IsEmbedding P.trackPoint :=
  IsEmbedding.subtypeVal.prodMap P.embedding

theorem track_mem (z : Times × E) : P.trackPoint z ∈ TrackSpace P.body.pts :=
  ⟨z.1.property,P.mem _⟩

theorem track_full : P.trackPoint '' univ = TrackSpace P.body.pts := by
  rw [trackPoint,image_univ,range_prodMap,Subtype.range_coe,← image_univ,P.full]

theorem track_continuous_iff (h : ∀ z, a (P.trackPoint z) = Q.trackPoint (f z)) :
    Continuous f ↔ ContinuousOn a (TrackSpace P.body.pts) := by
  rw [← P.track_full,P.track_embedding.isInducing.continuousOn_image_iff,continuousOn_univ,
    show a ∘ P.trackPoint = Q.trackPoint ∘ f from funext h,← Q.track_embedding.continuous_iff]

/-- A space-time coordinate change and its inverse on the chart. -/
theorem track_coordinates (i : E) : ∃ u w : ℝ × V → ℝ × V,
    SmoothOn u (P.trackPoint '' A.trackSource i) ∧
    SmoothOn w (A.trackCoord i '' A.trackSource i) ∧
    (∀ z ∈ A.trackSource i, u (P.trackPoint z) = A.trackCoord i z) ∧
    (∀ z ∈ A.trackSource i, w (A.trackCoord i z) = P.trackPoint z) := by
  obtain ⟨u,hu,eu⟩ := P.coordinates i
  obtain ⟨w,hw,hl,_⟩ := hu.inverse_exists
  refine ⟨timeLift u,timeLift w,(timeLift_smooth hu.smooth).mono ?_,
    (timeLift_smooth hw.smooth).mono ?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨z.1.property,mem_image_of_mem _ hz⟩
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨z.1.property,?_⟩
    change A.coord i z.2 ∈ _
    rw [← eu _ hz]
    exact hu.maps (mem_image_of_mem _ hz)
  · intro z hz
    exact Prod.ext rfl (eu _ hz)
  · intro z hz
    refine Prod.ext rfl ?_
    change w (A.coord i z.2) = P.point z.2
    rw [← eu _ hz,hl (mem_image_of_mem _ hz)]

theorem smoothTrack_of_express (h : ∀ z, a (P.trackPoint z) = Q.trackPoint (f z))
    (ha : SmoothOn a (TrackSpace P.body.pts)) : A.SmoothTrack B f := by
  refine ⟨(P.track_continuous_iff Q h).mpr ha.continuousOn,fun i j => ?_⟩
  obtain ⟨_,u,_,hu,_,eu⟩ := P.track_coordinates i
  obtain ⟨v,_,hv,_,ev,_⟩ := Q.track_coordinates j
  have hu' := hu.mono (image_mono (show A.trackOverlap B f i j ⊆ A.trackSource i from
    inter_subset_left))
  have ha' := ha.comp hu' (by
    rintro _ ⟨z,hz,rfl⟩
    rw [eu _ hz.1]
    exact P.track_mem z)
  refine ⟨v ∘ a ∘ u,hv.comp ha' ?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [comp_apply,eu _ hz.1,h]
    exact mem_image_of_mem _ hz.2
  · intro z hz
    rw [comp_apply,comp_apply,eu _ hz.1,h,ev _ hz.2]

theorem smoothTrack_express (h : ∀ z, a (P.trackPoint z) = Q.trackPoint (f z))
    (hf : A.SmoothTrack B f) : SmoothOn a (TrackSpace P.body.pts) := by
  rw [← P.track_full]
  apply SmoothOn.of_local
  rintro _ ⟨x,_,rfl⟩
  let i := x.2
  let j := (f x).2
  obtain ⟨U,hU,eU⟩ := P.track_embedding.isInducing.isOpen_iff.mp
    (A.trackOverlap_open B hf.1 i j)
  have ov (z : Times × E) (hz : P.trackPoint z ∈ U) : z ∈ A.trackOverlap B f i j := eU.le hz
  refine ⟨U,hU,eU.ge ⟨A.center i,B.center j⟩,?_⟩
  obtain ⟨g,hg,eg⟩ := hf.2 i j
  obtain ⟨u,_,hu,_,eu,_⟩ := P.track_coordinates i
  obtain ⟨_,v,_,hv,_,ev⟩ := Q.track_coordinates j
  have hu' := hu.mono (show P.trackPoint '' univ ∩ U ⊆ P.trackPoint '' A.trackSource i by
    rintro _ ⟨⟨z,_,rfl⟩,hz⟩
    exact mem_image_of_mem _ (ov z hz).1)
  have hg' := hg.comp hu' (by
    rintro _ ⟨⟨z,_,rfl⟩,hz⟩
    rw [eu _ (ov z hz).1]
    exact mem_image_of_mem _ (ov z hz))
  refine (hv.comp hg' ?_).congr ?_
  · rintro _ ⟨⟨z,_,rfl⟩,hz⟩
    rw [comp_apply,eu _ (ov z hz).1,eg _ (ov z hz)]
    exact mem_image_of_mem _ (ov z hz).2
  · rintro _ ⟨⟨z,_,rfl⟩,hz⟩
    rw [comp_apply,comp_apply,eu _ (ov z hz).1,eg _ (ov z hz),ev _ (ov z hz).2,h]

theorem smoothTrack_iff (h : ∀ z, a (P.trackPoint z) = Q.trackPoint (f z)) :
    A.SmoothTrack B f ↔ SmoothOn a (TrackSpace P.body.pts) :=
  ⟨P.smoothTrack_express Q h,P.smoothTrack_of_express Q h⟩

theorem trackMap_iff {s : Bool} {u : Times × E → Times × E}
    (h : ∀ z, a (P.trackPoint z) = P.trackPoint (u z)) :
    A.TrackMap s u ↔ Brunnian.TrackMap s P.body.pts a := by
  constructor
  · intro hu
    refine ⟨?_,?_,(P.track_continuous_iff P h).mp hu.continuous,
      fun hs => (P.smoothTrack_iff P h).mp (hu.smooth hs)⟩
    · intro y hy
      obtain ⟨z,_,rfl⟩ := P.track_full.ge hy
      rw [h]
      exact P.track_mem _
    · intro y hy
      obtain ⟨z,_,rfl⟩ := P.track_full.ge hy
      rw [h]
      exact congrArg Subtype.val (hu.level z)
  · intro ha
    refine ⟨fun z => ?_,(P.track_continuous_iff P h).mpr ha.continuous,
      fun hs => (P.smoothTrack_iff P h).mpr (ha.smooth hs)⟩
    have hz := ha.level _ (P.track_mem z)
    rw [h] at hz
    exact Subtype.ext hz

end Realization
end Brunnian.Classifying
