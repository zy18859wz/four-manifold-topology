module

public import Brunnian.StandardSphere.Link

/-!
# Jointly continuous motions of the ordinary sphere

A path of homeomorphisms with continuous evaluation in both directions
gives a level-preserving motion on the coordinate sphere. The converse
retains the tracks at every time and the full relative condition.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardSphere
open Appendix Set Function Topology

variable {n : ℕ} {s : Bool} {R : Set (S n)}
    {a b : ℝ × V → ℝ × V} {f g : Times × S n → S n}

def trackPoint : Times × S n → ℝ × V := Prod.map Subtype.val point

theorem track_embedding (hn : n < 10) : IsEmbedding (@trackPoint n) :=
  IsEmbedding.subtypeVal.prodMap (point_embedding hn)

theorem track_full (hn : n < 10) :
    (@trackPoint n) '' univ = TrackSpace (sphere n) := by
  rw [trackPoint,image_univ,range_prodMap,Subtype.range_coe,full hn]

theorem track_mem (hn : n < 10) (z : Times × S n) :
    trackPoint z ∈ TrackSpace (sphere n) := ⟨z.1.property,point_mem hn z.2⟩

/-- A formula in the ambient product traces the given map of time and space. -/
def Traces (a : ℝ × V → ℝ × V) (f : Times × S n → S n) : Prop :=
  ∀ (t : Times) (x : S n), a (t.val,point x) = (t.val,point (f (t,x)))

def expressTrack (f : Times × S n → S n) : ℝ × V → ℝ × V :=
  extend trackPoint (fun z => (z.1.val,point (f z))) id

theorem express_traces (hn : n < 10) (f : Times × S n → S n) :
    Traces (expressTrack f) f := fun t x =>
  (track_embedding hn).injective.extend_apply _ _ (t,x)

theorem Traces.trackMap (h : Traces a f) (hn : n < 10) (hc : Continuous f)
    (hs : s = true → SmoothOn a (TrackSpace (sphere n))) : TrackMap s (sphere n) a := by
  refine ⟨?_,?_,?_,hs⟩
  · intro y hy
    obtain ⟨⟨t,x⟩,_,rfl⟩ := (track_full hn).ge hy
    exact (h t x).symm ▸ track_mem hn (t,f (t,x))
  · intro y hy
    obtain ⟨⟨t,x⟩,_,rfl⟩ := (track_full hn).ge hy
    change (a (t.val,point x)).1 = t.val
    rw [h t x]
  · rw [← track_full hn,(track_embedding hn).isInducing.continuousOn_image_iff,
      continuousOn_univ]
    have eq : a ∘ trackPoint = fun z : Times × S n => (z.1.val,point (f z)) :=
      funext fun z => h z.1 z.2
    rw [eq]
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      ((point_embedding hn).continuous.comp hc)

theorem recover_track (hn : n < 10) (ha : TrackMap s (sphere n) a) :
    ∃ f : Times × S n → S n, Continuous f ∧ Traces a f := by
  have ex (z : Times × S n) : ∃ y : S n, point y = (a (trackPoint z)).2 :=
    (full hn).ge (ha.maps (track_mem hn z)).2
  choose f hf using ex
  refine ⟨f,?_,fun t x => Prod.ext (ha.level _ (track_mem hn (t,x))) (hf (t,x)).symm⟩
  rw [(point_embedding hn).continuous_iff,
    show point ∘ f = Prod.snd ∘ a ∘ trackPoint from funext hf]
  exact continuous_snd.comp
    (ha.continuous.comp_continuous (track_embedding hn).continuous (track_mem hn))

theorem track_left_iff (hn : n < 10) (ha : Traces a f) (hb : Traces b g) :
    (∀ t x, g (t,f (t,x)) = x) ↔ LeftInvOn b a (TrackSpace (sphere n)) := by
  constructor
  · intro h y hy
    obtain ⟨⟨t,x⟩,_,rfl⟩ := (track_full hn).ge hy
    change b (a (t.val,point x)) = (t.val,point x)
    rw [ha t x,hb,h]
  · intro hl t x
    have h := hl (track_mem hn (t,x))
    change b (a (t.val,point x)) = (t.val,point x) at h
    rw [ha t x,hb] at h
    exact point_inj hn (congrArg Prod.snd h)

theorem track_start_iff (hn : n < 10) (ha : Traces a f) :
    (∀ x, f (0,x) = x) ↔ (∀ y ∈ sphere n, a (0,y) = (0,y)) := by
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := (full hn).ge hy
    have eq := ha 0 x
    rw [h] at eq
    exact eq
  · intro h x
    exact point_inj hn (congrArg Prod.snd ((ha 0 x).symm.trans (h _ (point_mem hn x))))

theorem track_fixed_iff (hn : n < 10) (ha : Traces a f) :
    (∀ t, ∀ x ∈ R, f (t,x) = x) ↔
    (∀ t ∈ Times, ∀ y ∈ point '' R, a (t,y) = (t,y)) := by
  constructor
  · rintro h t ht _ ⟨x,hx,rfl⟩
    have e := ha ⟨t,ht⟩ x
    rwa [h _ x hx] at e
  · intro h t x hx
    have e := (ha t x).symm.trans (h t t.property _ (mem_image_of_mem _ hx))
    exact point_inj hn (congrArg Prod.snd e)

/-- Recover both tracks as jointly continuous families of homeomorphisms. -/
theorem recover_top (hn : n < 10) (H : Motion s (sphere n) (point '' R)) :
    ∃ J : TopologicalMotion n,
      Traces H.F (fun z => J.atTime z.1 z.2) ∧
      Traces H.G (fun z => (J.atTime z.1).symm z.2) ∧
      ∀ t, ∀ x ∈ R, J.atTime t x = x := by
  obtain ⟨f,hf,ha⟩ := recover_track hn H.forward
  obtain ⟨g,hg,hb⟩ := recover_track hn H.backward
  let e (t : Times) : S n ≃ₜ S n :=
    ⟨⟨fun x => f (t,x),fun x => g (t,x),(track_left_iff hn ha hb).mpr H.left t,
      (track_left_iff hn hb ha).mpr H.right t⟩,
      hf.comp (continuous_const.prodMk continuous_id),
      hg.comp (continuous_const.prodMk continuous_id)⟩
  exact ⟨⟨e,(track_start_iff hn ha).mpr H.start,hf,hg⟩,ha,hb,
    (track_fixed_iff hn ha).mpr H.fixed⟩

/-- Realize the given homeomorphisms in ambient coordinates. -/
theorem realize_tracks (hn : n < 10) (J : TopologicalMotion n)
    (fix : ∀ t, ∀ x ∈ R, J.atTime t x = x)
    (hs : s = true → SmoothOn (expressTrack (fun z => J.atTime z.1 z.2)) (TrackSpace (sphere n)))
    (hi : s = true → SmoothOn (expressTrack (fun z => (J.atTime z.1).symm z.2))
      (TrackSpace (sphere n))) :
    ∃ H : Motion s (sphere n) (point '' R),
      Traces H.F (fun z => J.atTime z.1 z.2) ∧
      Traces H.G (fun z => (J.atTime z.1).symm z.2) := by
  have ha := express_traces hn (fun z => J.atTime z.1 z.2)
  have hb := express_traces hn (fun z => (J.atTime z.1).symm z.2)
  exact ⟨⟨_,_,ha.trackMap hn J.continuous hs,hb.trackMap hn J.continuous_inv hi,
    (track_left_iff hn ha hb).mp (fun t => (J.atTime t).symm_apply_apply),
    (track_left_iff hn hb ha).mp (fun t => (J.atTime t).apply_symm_apply),
    (track_start_iff hn ha).mp J.start,(track_fixed_iff hn ha).mp fix⟩,ha,hb⟩

end Brunnian.StandardSphere
