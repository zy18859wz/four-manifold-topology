module

public import Brunnian.StandardDisk.Diff

/-!
# Smoothness of a motion on the closed cylinder

The local extension test includes both end faces, the side boundary,
and their intersection. The map and its inverse use the same time
coordinate.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Appendix Set Function Topology
open StandardSphere (pad trim pad_disk)
open scoped ContDiff

variable {n : ℕ} {s : Bool} {a b : ℝ × V → ℝ × V} {f g : Times × B n → B n}

/-- Smoothness at all points of the product of the closed interval and disk. -/
def JointSmooth (f : Times × B n → B n) : Prop :=
  LocallySmooth (X := Times ×ˢ closed n)
    (fun z => (f (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩)).val)

theorem joint_extension_iff :
    JointSmooth f ↔ ∃ F : ℝ × E n → E n, ContDiff ℝ ∞ F ∧
      ∀ t : Times, ∀ x : B n, F (t.val,x.val) = (f (t,x)).val := by
  constructor
  · intro h
    obtain ⟨F,hF,he⟩ := LocallySmooth.extension h (isClosed_Icc.prod Metric.isClosed_closedBall)
    exact ⟨F,hF,fun t x => he ⟨(t.val,x.val),t.property,x.property⟩⟩
  · rintro ⟨F,hF,he⟩
    exact LocallySmooth.of_extension hF
      (fun z => he ⟨z.val.1,z.property.1⟩ ⟨z.val.2,z.property.2⟩)

theorem JointSmooth.slice (h : JointSmooth f) (t : Times) : Smooth (fun x => f (t,x)) := by
  obtain ⟨F,hF,he⟩ := joint_extension_iff.mp h
  exact smooth_extension_iff.mpr
    ⟨fun x => F (t.val,x),hF.comp (contDiff_const.prodMk contDiff_id),he t⟩

def trackPoint : Times × B n → ℝ × V := Prod.map Subtype.val point

theorem track_embedding (hn : n ≤ 10) : IsEmbedding (@trackPoint n) :=
  IsEmbedding.subtypeVal.prodMap (point_embedding hn)

theorem track_full (hn : n ≤ 10) :
    (@trackPoint n) '' univ = TrackSpace (disk n) := by
  rw [trackPoint,image_univ,range_prodMap,Subtype.range_coe,full hn]

theorem track_mem (hn : n ≤ 10) (z : Times × B n) :
    trackPoint z ∈ TrackSpace (disk n) := ⟨z.1.property,point_mem hn z.2⟩

def Traces (a : ℝ × V → ℝ × V) (f : Times × B n → B n) : Prop :=
  ∀ t : Times, ∀ x : B n, a (t.val,point x) = (t.val,point (f (t,x)))

def expressTrack (f : Times × B n → B n) : ℝ × V → ℝ × V :=
  extend trackPoint (fun z => (z.1.val,point (f z))) id

theorem express_traces (hn : n ≤ 10) (f : Times × B n → B n) :
    Traces (expressTrack f) f := fun t x =>
  (track_embedding hn).injective.extend_apply _ _ (t,x)

theorem Traces.smooth_iff (h : Traces a f) (hn : n ≤ 10) :
    JointSmooth f ↔ SmoothOn a (TrackSpace (disk n)) := by
  rw [joint_extension_iff]
  constructor
  · rintro ⟨F,hF,he⟩
    have hs : ContDiff ℝ ∞ (fun z : ℝ × V => (z.1,pad n (F (z.1,trim hn z.2)))) :=
      contDiff_fst.prodMk ((pad n).contDiff.comp
        (hF.comp (contDiff_fst.prodMk ((trim hn).contDiff.comp contDiff_snd))))
    apply (SmoothOn.of_contDiff hs).congr
    intro z hz
    obtain ⟨⟨t,x⟩,_,rfl⟩ := (track_full hn).ge hz
    change a (t.val,point x) = (t.val,pad n (F (t.val,trim hn (point x))))
    rw [h,trim_point,he]
    rfl
  · intro ha
    have hc : IsClosed (disk n) := by
      rw [← pad_disk hn]
      exact ((isCompact_closedBall _ _).image (pad n).continuous).isClosed
    obtain ⟨A,hA,e⟩ := ha.global_extension (isClosed_Icc.prod hc)
    refine ⟨fun z => trim hn (A (z.1,pad n z.2)).2,
      (trim hn).contDiff.comp (contDiff_snd.comp
        (hA.comp (contDiff_fst.prodMk ((pad n).contDiff.comp contDiff_snd)))),fun t x => ?_⟩
    change trim hn (A (t.val,point x)).2 = _
    rw [e (show (t.val,point x) ∈ TrackSpace (disk n) from track_mem hn (t,x)),h]
    exact trim_point hn _

theorem Traces.track_iff (h : Traces a f) (hn : n ≤ 10) :
    TrackMap s (disk n) a ↔ Continuous f ∧ (s = true → JointSmooth f) := by
  have c : ContinuousOn a (TrackSpace (disk n)) ↔ Continuous f := by
    rw [← track_full hn,(track_embedding hn).isInducing.continuousOn_image_iff,
      continuousOn_univ,show a ∘ trackPoint = fun z => (z.1.val,point (f z)) from
        funext fun z => h z.1 z.2]
    refine ⟨fun k => (point_embedding hn).continuous_iff.mpr (continuous_snd.comp k),?_⟩
    exact fun k => (continuous_subtype_val.comp continuous_fst).prodMk
      ((point_embedding hn).continuous.comp k)
  refine ⟨fun k => ⟨c.mp k.continuous,fun hs => (h.smooth_iff hn).mpr (k.smooth hs)⟩,?_⟩
  rintro ⟨hc,hs⟩
  refine ⟨?_,?_,c.mpr hc,fun u => (h.smooth_iff hn).mp (hs u)⟩
  · intro y hy
    obtain ⟨⟨t,x⟩,_,rfl⟩ := (track_full hn).ge hy
    exact (h t x).symm ▸ track_mem hn (t,f (t,x))
  · intro y hy
    obtain ⟨⟨t,x⟩,_,rfl⟩ := (track_full hn).ge hy
    change (a (t.val,point x)).1 = t.val
    rw [h t x]

theorem recover_track (hn : n ≤ 10) (ha : TrackMap s (disk n) a) :
    ∃ f : Times × B n → B n, Traces a f := by
  choose f hf using fun z => (full hn).ge (ha.maps (track_mem hn z)).2
  exact ⟨f,fun t x => Prod.ext (ha.level _ (track_mem hn (t,x))) (hf (t,x)).symm⟩

theorem Traces.left_iff (h : Traces a f) (k : Traces b g) (hn : n ≤ 10) :
    (∀ t x, g (t,f (t,x)) = x) ↔ LeftInvOn b a (TrackSpace (disk n)) := by
  constructor
  · intro l y hy
    obtain ⟨⟨t,x⟩,_,rfl⟩ := (track_full hn).ge hy
    change b (a (t.val,point x)) = (t.val,point x)
    rw [h t x,k,l]
  · intro l t x
    have e := l (track_mem hn (t,x))
    change b (a (t.val,point x)) = (t.val,point x) at e
    rw [h t x,k] at e
    exact point_inj hn (congrArg Prod.snd e)

end Brunnian.StandardDisk
