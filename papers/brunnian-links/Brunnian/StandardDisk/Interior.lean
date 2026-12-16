module

public import Brunnian.StandardDisk.Subsets

/-!
# Interior and boundary charts of Euclidean subsets

An intrinsic full-dimensional interior in the coordinate model is
exactly the ambient Euclidean interior. This remains true for arbitrary
subsets, including the drilled region before its corners are rounded.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function Topology TopologicalSpace
open Appendix (E)
open StandardSphere (pad trim pad_embedding pad_trim trim_pad pad_plane)
open scoped Manifold ContDiff

variable {n m : ℕ} {X : Set (E n)} {Y : Set (E m)} {a : V → V} {f : E n → E m}

theorem pad_plane_subset (X : Set (E n)) : pad n '' X ⊆ plane n := by
  rintro _ ⟨x,_,rfl⟩
  exact pad_plane x

theorem pad_inter (hn : n ≤ 10) (X : Set (E n)) (W : Set (E n)) :
    pad n '' (X ∩ W) = (pad n '' X) ∩ trim hn ⁻¹' W := by
  ext v
  constructor
  · rintro ⟨x,⟨hx,hw⟩,rfl⟩
    exact ⟨mem_image_of_mem _ hx,by rwa [mem_preimage,trim_pad]⟩
  · rintro ⟨⟨x,hx,rfl⟩,hw⟩
    exact ⟨x,⟨hx,by simpa using hw⟩,rfl⟩

theorem pad_range (hn : n ≤ 10) : range (pad n) = plane n := (model hn).image

theorem pad_interior (hn : n ≤ 10) (X : Set (E n)) :
    pad n '' interior X = inside n (pad n '' X) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    let U := trim hn ⁻¹' interior X
    have ho : IsOpen U := isOpen_interior.preimage (trim hn).continuous
    have eq : (pad n '' X) ∩ U = plane n ∩ U := by
      refine Subset.antisymm (inter_subset_inter (pad_plane_subset _) Subset.rfl) ?_
      rintro y ⟨hy,hw⟩
      exact ⟨⟨_,interior_subset hw,pad_trim hn hy⟩,hw⟩
    refine ⟨mem_image_of_mem _ (interior_subset hx),U,U,ho,ho,?_,?_⟩
    · change trim hn (pad n x) ∈ interior X
      rwa [trim_pad]
    · rw [eq]
  · intro y hy
    obtain ⟨U,ho,hU,sub⟩ := Partner.plane_local (pad_plane_subset X) hy
    obtain ⟨x,hx,rfl⟩ := inside_subset hy
    refine ⟨x,mem_interior_iff_mem_nhds.mpr ?_,rfl⟩
    apply Filter.mem_of_superset ((ho.preimage (pad n).continuous).mem_nhds hU)
    exact fun _ hz => (pad_embedding hn).injective.mem_set_image.mp (sub ⟨pad_plane _,hz⟩)

def interiorDomain (X : Set (E n)) : Opens (E n) := ⟨interior X,isOpen_interior⟩

def interiorModel (hn : n ≤ 10) (X : Set (E n)) :
    Euclidean.Realization (𝓡 n) (interiorDomain X) (inside n (pad n '' X)) :=
  { openModel hn (interiorDomain X) with
    image := (openModel hn (interiorDomain X)).image.trans (pad_interior hn X) }

theorem interior_diff_iff (hn : n ≤ 10) (hm : m ≤ 10) :
    Diffeomorphic (inside n (pad n '' X)) (inside m (pad m '' Y)) ↔
      Nonempty (interiorDomain X ≃ₘ⟮𝓡 n,𝓡 m⟯ interiorDomain Y) :=
  (interiorModel hn X).diffeomorphic_iff (interiorModel hm Y)

theorem SmoothEquivalent.interior {Y : Set (E n)} (h : SmoothEquivalent X Y) (hn : n ≤ 10) :
    Nonempty (interiorDomain X ≃ₘ⟮𝓡 n,𝓡 n⟯ interiorDomain Y) :=
  (interior_diff_iff hn hn).mp (((smoothEquivalent_coordinate hn hn).mp h).inside n)

def halfSpace : Set (E 4) := {x | 0 ≤ x 0}

theorem pad_half : pad 4 '' halfSpace = half 4 := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨pad_plane _,hx⟩
  · rintro y ⟨hy,h⟩
    exact ⟨trim (by decide : 4 ≤ 10) y,h,pad_trim (by decide) hy⟩

/-- Local smooth half-space charts of the rounded four-dimensional exterior. -/
def SmoothBoundary (X : Set (E 4)) : Prop :=
  ∀ x ∈ X, ∃ U W : Set (E 4), IsOpen U ∧ IsOpen W ∧ x ∈ U ∧
    SmoothEquivalent (X ∩ U) (halfSpace ∩ W)

theorem smoothBoundary_iff (X : Set (E 4)) :
    SmoothBoundary X ↔ ManifoldDim 4 (pad 4 '' X) := by
  let h : 4 ≤ 10 := by decide
  constructor
  · intro c
    refine ⟨by decide,h,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨U,W,ho,hw,xu,e⟩ := c x hx
    have q := (smoothEquivalent_coordinate h h).mp e
    rw [pad_inter h,pad_inter h,pad_half] at q
    exact ⟨_,_,ho.preimage (trim h).continuous,hw.preimage (trim h).continuous,
      by rwa [mem_preimage,trim_pad],q⟩
  · intro c x hx
    obtain ⟨U,W,ho,hw,xu,e⟩ := c.2.2 _ (mem_image_of_mem _ hx)
    refine ⟨_,_,ho.preimage (pad 4).continuous,hw.preimage (pad 4).continuous,xu,
      (smoothEquivalent_coordinate h h).mpr ?_⟩
    rw [image_inter_preimage,image_inter_preimage,pad_half]
    exact e

end Brunnian.StandardDisk
