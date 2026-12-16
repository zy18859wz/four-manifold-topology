module

public import Brunnian.StandardDisk.Smooth

/-!
# Smooth maps of Euclidean subsets

The same local extension test treats the closed products of disks,
the hemispheres, and compact rounded exteriors. A smooth inverse is
tested on the actual image. There are no conditions on the formulas
off the indicated sets.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function Topology
open Appendix (E)
open StandardSphere (pad trim pad_embedding pad_trim trim_pad pad_plane)
open scoped ContDiff

variable {n m : ℕ}

/-- Smooth embedding of a specified subset into another one. -/
structure EmbeddingOn (f : E n → E m) (X : Set (E n)) (Y : Set (E m)) : Prop where
  maps : MapsTo f X Y
  smooth : SmoothOn f X
  inverse : ∃ g : E m → E n, LeftInvOn g f X ∧ SmoothOn g (f '' X)

structure DiffeomorphismOn (f : E n → E m) (X : Set (E n)) (Y : Set (E m)) : Prop
    extends EmbeddingOn f X Y where
  onto : SurjOn f X Y

/-- Local smooth extensions of a homeomorphism and its inverse. -/
def SmoothEquivalent (X : Set (E n)) (Y : Set (E m)) : Prop :=
  ∃ e : X ≃ₜ Y, LocallySmooth (Subtype.val ∘ e) ∧ LocallySmooth (Subtype.val ∘ e.symm)

variable {f : E n → E m} {g : E m → E n} {X : Set (E n)} {Y : Set (E m)} {a b : V → V}

theorem EmbeddingOn.inj (h : EmbeddingOn f X Y) : InjOn f X := h.inverse.choose_spec.1.injOn

theorem DiffeomorphismOn.image (h : DiffeomorphismOn f X Y) : f '' X = Y :=
  Subset.antisymm h.maps.image_subset h.onto

theorem local_iff {φ : X → E m} (he : ∀ x : X, f x.val = φ x) :
    LocallySmooth φ ↔ SmoothOn f X := by
  constructor
  · intro h x hx
    obtain ⟨U,ho,hu,F,hF,e⟩ := h ⟨x,hx⟩
    exact ⟨U,ho,hu,F,hF,fun y hy => (he ⟨y,hy.1⟩).trans (e ⟨y,hy.1⟩ hy.2).symm⟩
  · intro h x
    obtain ⟨U,ho,hu,F,hF,e⟩ := h x.val x.property
    exact ⟨U,ho,hu,F,hF,fun y hy => (e ⟨y.property,hy⟩).symm.trans (he y)⟩

theorem smoothEquivalent_iff :
    SmoothEquivalent X Y ↔ ∃ f : E n → E m, DiffeomorphismOn f X Y := by
  constructor
  · rintro ⟨e,hs,hi⟩
    let f := extend Subtype.val (Subtype.val ∘ e) (fun _ => 0)
    let g := extend Subtype.val (Subtype.val ∘ e.symm) (fun _ => 0)
    have u (x : X) : f x.val = (e x).val := Subtype.val_injective.extend_apply _ _ x
    have v (y : Y) : g y.val = (e.symm y).val := Subtype.val_injective.extend_apply _ _ y
    have maps : MapsTo f X Y := fun x hx => (u ⟨x,hx⟩).symm ▸ (e ⟨x,hx⟩).property
    refine ⟨f,⟨maps,(local_iff u).mp hs,g,?_,((local_iff v).mp hi).mono maps.image_subset⟩,?_⟩
    · intro x hx
      have h := congrArg g (u ⟨x,hx⟩)
      rw [v,e.symm_apply_apply] at h
      exact h
    · intro y hy
      exact ⟨_,(e.symm ⟨y,hy⟩).property,
        (u _).trans (congrArg (Subtype.val : Y → E m) (e.apply_symm_apply ⟨y,hy⟩))⟩
  · rintro ⟨k,h⟩
    obtain ⟨l,hl,sl⟩ := h.inverse
    rw [h.image] at sl
    have maps : MapsTo l Y X := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := h.onto hy
      rwa [hl hx]
    have inv : LeftInvOn k l Y := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := h.onto hy
      rw [hl hx]
    let e : X ≃ₜ Y := ⟨⟨h.maps.restrict k X Y,maps.restrict l Y X,
      fun x => Subtype.ext (hl x.property),fun y => Subtype.ext (inv y.property)⟩,
      h.smooth.continuousOn.domRestrict.subtype_mk _,sl.continuousOn.domRestrict.subtype_mk _⟩
    exact ⟨e,(local_iff (f := k) (fun _ => rfl)).mpr h.smooth,
      (local_iff (f := l) (fun _ => rfl)).mpr sl⟩

/-- A coordinate formula for a map of Euclidean subsets. -/
def Represents (a : V → V) (f : E n → E m) (X : Set (E n)) : Prop :=
  ∀ x ∈ X, a (pad n x) = pad m (f x)

namespace Represents

theorem canonical (hn : n ≤ 10) (f : E n → E m) (X : Set (E n)) :
    Represents (pad m ∘ f ∘ trim hn) f X := by
  intro x _
  simp

theorem recover (hm : m ≤ 10) (h : MapsTo a (pad n '' X) (pad m '' Y)) :
    Represents a (trim hm ∘ a ∘ pad n) X := by
  intro x hx
  obtain ⟨y,_,e⟩ := h (mem_image_of_mem _ hx)
  rw [comp_apply,comp_apply,← e,trim_pad]

variable (h : Represents a f X)
include h

theorem mono {A : Set (E n)} (s : A ⊆ X) : Represents a f A := fun _ hx => h _ (s hx)

theorem image : a '' (pad n '' X) = pad m '' (f '' X) := by
  rw [← image_comp,← image_comp]
  exact image_congr fun x hx => h x hx

theorem maps_iff (hm : m ≤ 10) :
    MapsTo a (pad n '' X) (pad m '' Y) ↔ MapsTo f X Y := by
  rw [mapsTo_iff_image_subset,h.image,
    image_subset_image_iff (pad_embedding hm).injective,mapsTo_iff_image_subset]

theorem smooth_iff (hn : n ≤ 10) (hm : m ≤ 10) :
    SmoothOn a (pad n '' X) ↔ SmoothOn f X := by
  constructor
  · intro ha
    have t := ha.comp (SmoothOn.of_contDiff (pad n).contDiff) (mapsTo_image _ _)
    apply ((SmoothOn.of_contDiff (trim hm).contDiff).comp t (mapsTo_image _ _)).congr
    intro x hx
    rw [comp_apply,comp_apply,h x hx,trim_pad]
  · intro hf
    have mt : MapsTo (trim hn) (pad n '' X) X := by
      rintro _ ⟨x,hx,rfl⟩
      rwa [trim_pad]
    have t := hf.comp (SmoothOn.of_contDiff (trim hn).contDiff) mt
    apply ((SmoothOn.of_contDiff (pad m).contDiff).comp t (mapsTo_image _ _)).congr
    rintro _ ⟨x,hx,rfl⟩
    rw [comp_apply,comp_apply,trim_pad,h x hx]

theorem left_iff (hn : n ≤ 10) (k : Represents b g (f '' X)) :
    LeftInvOn b a (pad n '' X) ↔ LeftInvOn g f X := by
  constructor
  · intro l x hx
    apply (pad_embedding hn).injective
    rw [← k _ (mem_image_of_mem f hx),← h x hx,l (mem_image_of_mem _ hx)]
  · rintro l _ ⟨x,hx,rfl⟩
    rw [h _ hx,k _ (mem_image_of_mem f hx),l hx]

theorem emb_iff (hn : n ≤ 10) (hm : m ≤ 10) :
    IsEmb a (pad n '' X) (pad m '' Y) ↔ EmbeddingOn f X Y := by
  constructor
  · intro ha
    obtain ⟨b,hl,hb⟩ := ha.inverse
    rw [h.image] at hb
    have mb : MapsTo b (pad m '' (f '' X)) (pad n '' X) := by
      rw [← h.image]
      rintro _ ⟨x,hx,rfl⟩
      rwa [hl hx]
    have k := recover hn mb
    exact ⟨(h.maps_iff hm).mp ha.maps,(h.smooth_iff hn hm).mp ha.smooth,
      _,(h.left_iff hn k).mp hl,(k.smooth_iff hm hn).mp hb⟩
  · intro hf
    obtain ⟨g,hl,hg⟩ := hf.inverse
    have k := canonical hm g (f '' X)
    refine ⟨(h.maps_iff hm).mpr hf.maps,(h.smooth_iff hn hm).mpr hf.smooth,
      _,(h.left_iff hn k).mpr hl,?_⟩
    rw [h.image]
    exact (k.smooth_iff hm hn).mpr hg

theorem diff_iff (hn : n ≤ 10) (hm : m ≤ 10) :
    IsDiff a (pad n '' X) (pad m '' Y) ↔ DiffeomorphismOn f X Y := by
  constructor
  · intro ha
    have q := (pad_embedding hm).injective.image_injective (h.image.symm.trans ha.image)
    exact ⟨(h.emb_iff hn hm).mp ha.toIsEmb,q.ge⟩
  · intro hf
    exact ⟨(h.emb_iff hn hm).mpr hf.toEmbeddingOn,(h.image.trans
      (congrArg (pad m '' ·) hf.image)).ge⟩

end Represents

theorem smoothEquivalent_coordinate (hn : n ≤ 10) (hm : m ≤ 10) :
    SmoothEquivalent X Y ↔ Diffeomorphic (pad n '' X) (pad m '' Y) := by
  rw [smoothEquivalent_iff]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨_,((Represents.canonical hn f X).diff_iff hn hm).mpr hf⟩
  · rintro ⟨a,ha⟩
    exact ⟨_,((Represents.recover hm ha.maps).diff_iff hn hm).mp ha⟩

end Brunnian.StandardDisk
