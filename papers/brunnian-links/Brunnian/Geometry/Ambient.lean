module

public import Brunnian.Geometry.Restriction
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Compactness.Compact

/-!
# Ambient isotopies and equivalence of pairs

An ambient isotopy is a level-preserving automorphism of the product
[0,1] × X starting at the identity. Forward and inverse are jointly
continuous. In the smooth category they are jointly smooth up to the ends.
The relative set is fixed at **every** time.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function
open scoped ContDiff

/-- A homeomorphism with a specified ambient formula on its source. -/
structure TopIso (f : V → V) (X Y : Region) : Prop where
  maps : MapsTo f X Y
  continuous : ContinuousOn f X
  inverse : ∃ g : V → V, MapsTo g Y X ∧ ContinuousOn g Y ∧
    LeftInvOn g f X ∧ LeftInvOn f g Y

variable {X Y Z U W : Region} {f g : V → V}

theorem IsDiff.top (h : IsDiff f X Y) : TopIso f X Y := by
  obtain ⟨g,hg,hl,hr⟩ := h.inverse_exists
  exact ⟨h.maps,h.smooth.continuousOn,g,hg.maps,hg.smooth.continuousOn,hl,hr⟩

namespace TopIso

theorem inj (h : TopIso f X Y) : InjOn f X := h.inverse.choose_spec.2.2.1.injOn

theorem onto (h : TopIso f X Y) : SurjOn f X Y := by
  obtain ⟨k,hk,_,_,hr⟩ := h.inverse
  exact fun y hy => ⟨k y,hk hy,hr hy⟩

theorem image (h : TopIso f X Y) : f '' X = Y := Subset.antisymm h.maps.image_subset h.onto

theorem inverse_exists (h : TopIso f X Y) :
    ∃ k, TopIso k Y X ∧ LeftInvOn k f X ∧ LeftInvOn f k Y := by
  obtain ⟨k,hm,hk,hl,hr⟩ := h.inverse
  exact ⟨k,⟨hm,hk,f,h.maps,h.continuous,hr,hl⟩,hl,hr⟩

theorem homeomorphic (h : TopIso f X Y) : Homeomorphic X Y := by
  obtain ⟨k,hk,hc,hl,hr⟩ := h.inverse
  exact ⟨⟨⟨h.maps.restrict f X Y,hk.restrict k Y X,
    fun x => Subtype.ext (hl x.property),fun y => Subtype.ext (hr y.property)⟩,
    h.continuous.domRestrict.subtype_mk _,hc.domRestrict.subtype_mk _⟩⟩

theorem comp (hg : TopIso g Y Z) (hf : TopIso f X Y) : TopIso (g ∘ f) X Z := by
  obtain ⟨a,ha,ca,la,ra⟩ := hf.inverse
  obtain ⟨b,hb,cb,lb,rb⟩ := hg.inverse
  exact ⟨hg.maps.comp hf.maps,hg.continuous.comp hf.continuous hf.maps,
    a ∘ b,ha.comp hb,ca.comp cb hb,
    fun _ hx => (congrArg a (lb (hf.maps hx))).trans (la hx),
    fun _ hz => (congrArg g (ra (hb hz))).trans (rb hz)⟩

theorem restrict (h : TopIso f X Y) (hs : U ⊆ X) (he : f '' U = W) :
    TopIso f U W := by
  subst W
  obtain ⟨a,ha,ca,la,ra⟩ := h.inverse
  exact ⟨mapsTo_image _ _,h.continuous.mono hs,a,
    by rintro _ ⟨x,hx,rfl⟩; rwa [la (hs hx)],
    ca.mono ((image_mono hs).trans h.maps.image_subset),
    fun _ hx => la (hs hx), fun _ hy => ra ((image_mono hs).trans h.maps.image_subset hy)⟩

theorem sdiff (h : TopIso f X Y) (hs : U ⊆ X) (he : f '' U = W) :
    TopIso f (X \ U) (Y \ W) := by
  apply h.restrict sdiff_subset
  rw [h.inj.image_sdiff_subset hs,he,h.image]

end TopIso

abbrev Times := Icc (0 : ℝ) 1
abbrev TrackSpace (X : Region) := Times ×ˢ X

/-- The regularity of a level-preserving map, including the start and end
faces and the entire side boundary. -/
structure TrackMap (s : Bool) (X : Region) (F : ℝ × V → ℝ × V) : Prop where
  maps : MapsTo F (TrackSpace X) (TrackSpace X)
  level : ∀ z ∈ TrackSpace X, (F z).1 = z.1
  continuous : ContinuousOn F (TrackSpace X)
  smooth : s = true → SmoothOn F (TrackSpace X)

structure Motion (s : Bool) (X R : Region) where
  F : ℝ × V → ℝ × V
  G : ℝ × V → ℝ × V
  forward : TrackMap s X F
  backward : TrackMap s X G
  left : LeftInvOn G F (TrackSpace X)
  right : LeftInvOn F G (TrackSpace X)
  start : ∀ x ∈ X, F (0,x) = (0,x)
  fixed : ∀ t ∈ Times, ∀ x ∈ R, F (t,x) = (t,x)

variable {s : Bool} {R : Region} {F G : ℝ × V → ℝ × V}

theorem TrackMap.comp (hg : TrackMap s X G) (hf : TrackMap s X F) :
    TrackMap s X (G ∘ F) :=
  ⟨hg.maps.comp hf.maps,fun _ hz => (hg.level _ (hf.maps hz)).trans (hf.level _ hz),
    hg.continuous.comp hf.continuous hf.maps,
    fun hs => (hg.smooth hs).comp (hf.smooth hs) hf.maps⟩

namespace Motion

def last (H : Motion s X R) (x : V) : V := (H.F (1,x)).2

theorem at_end (H : Motion s X R) {x : V} (hx : x ∈ X) :
    H.F (1,x) = (1,H.last x) :=
  Prod.ext (H.forward.level _ ⟨right_mem_Icc.mpr zero_le_one,hx⟩) rfl

def refl (s : Bool) (X R : Region) : Motion s X R where
  F := id
  G := id
  forward := ⟨fun _ h => h,fun _ _ => rfl,continuousOn_id,fun _ => .id _⟩
  backward := ⟨fun _ h => h,fun _ _ => rfl,continuousOn_id,fun _ => .id _⟩
  left := fun _ _ => rfl
  right := fun _ _ => rfl
  start := fun _ _ => rfl
  fixed := fun _ _ _ _ => rfl

def comp (H K : Motion s X R) : Motion s X R where
  F := H.F ∘ K.F
  G := K.G ∘ H.G
  forward := H.forward.comp K.forward
  backward := K.backward.comp H.backward
  left := fun _ hz => (congrArg K.G (H.left (K.forward.maps hz))).trans (K.left hz)
  right := fun _ hz => (congrArg H.F (K.right (H.backward.maps hz))).trans (H.right hz)
  start := fun x hx => (congrArg H.F (K.start x hx)).trans (H.start x hx)
  fixed := fun t ht x hx => (congrArg H.F (K.fixed t ht x hx)).trans (H.fixed t ht x hx)

def symm (H : Motion s X R) (hR : R ⊆ X) : Motion s X R where
  F := H.G
  G := H.F
  forward := H.backward
  backward := H.forward
  left := H.right
  right := H.left
  start x hx := by
    have h := H.left (show ((0 : ℝ),x) ∈ TrackSpace X from ⟨left_mem_Icc.mpr zero_le_one,hx⟩)
    rwa [H.start x hx] at h
  fixed t ht x hx := by
    have h := H.left (show (t,x) ∈ TrackSpace X from ⟨ht,hR hx⟩)
    rwa [H.fixed t ht x hx] at h

def forget (H : Motion s X R) : Motion false X R :=
  ⟨H.F,H.G,⟨H.forward.maps,H.forward.level,H.forward.continuous,by simp⟩,
    ⟨H.backward.maps,H.backward.level,H.backward.continuous,by simp⟩,H.left,H.right,H.start,H.fixed⟩

theorem maps (H : Motion s X R) : MapsTo H.last X X :=
  fun _ hx => (H.forward.maps (show ((1 : ℝ),_) ∈ TrackSpace X from
    ⟨right_mem_Icc.mpr zero_le_one,hx⟩)).2

theorem continuous (H : Motion s X R) : ContinuousOn H.last X :=
  continuous_snd.continuousOn.comp
    (H.forward.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨right_mem_Icc.mpr zero_le_one,hx⟩)) (mapsTo_univ _ _)

theorem smooth (H : Motion true X R) : SmoothOn H.last X := by
  have hc : SmoothOn (fun x : V => ((1 : ℝ),x)) X :=
    .of_contDiff (contDiff_const.prodMk contDiff_id)
  exact (SmoothOn.of_contDiff contDiff_snd).comp
    ((H.forward.smooth rfl).comp hc (fun _ hx => ⟨right_mem_Icc.mpr zero_le_one,hx⟩))
    (mapsTo_univ _ _)

theorem comp_last (H K : Motion s X R) : EqOn (H.comp K).last (H.last ∘ K.last) X := by
  intro x hx
  change (H.F (K.F (1,x))).2 = _
  rw [K.at_end hx]
  rfl

theorem left_last (H : Motion s X R) (hr : R ⊆ X) : LeftInvOn (H.symm hr).last H.last X := by
  intro x hx
  have h := H.left (show ((1 : ℝ),x) ∈ TrackSpace X from ⟨right_mem_Icc.mpr zero_le_one,hx⟩)
  rw [H.at_end hx] at h
  exact congrArg Prod.snd h

theorem top (H : Motion s X R) (hr : R ⊆ X) : TopIso H.last X X :=
  ⟨H.maps,H.continuous,(H.symm hr).last,(H.symm hr).maps,(H.symm hr).continuous,
    H.left_last hr,(H.symm hr).left_last hr⟩

theorem diff (H : Motion true X R) (hr : R ⊆ X) : IsDiff H.last X X :=
  ⟨⟨H.maps,H.smooth,(H.symm hr).last,H.left_last hr,
    (H.symm hr).smooth.mono H.maps.image_subset⟩,(H.top hr).onto⟩

end Motion
end Brunnian
