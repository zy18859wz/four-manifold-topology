module

public import Brunnian.Units.Capping
public import Brunnian.Units.Stereo

/-!
# Bounding balls and the exterior of an unknot

We exhibit an explicit spanning ball for the standard core. In the other
direction we use the motion of disks in positive codimension and uniqueness
of tubular neighborhoods. The boundary and interior images are calculated
from the actual embeddings.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function
open scoped ContDiff

/-- Smooth unknottedness as a bounding ball. -/
def Bounds (L X : Region) : Prop := ∃ b, IsEmb b (disk 3) X ∧ b '' sphere 2 = L

theorem bounds_iff_spanned {L X : Region} :
    Bounds L X ↔ Spanned (fun _ : Unit => L) X := by
  constructor
  · rintro ⟨b,hb,he⟩
    exact ⟨fun _ => b,fun _ => hb,fun _ _ h => False.elim (h (Subsingleton.elim _ _)),
      fun _ => he⟩
  · rintro ⟨b,hb,_,he⟩
    exact ⟨b (),hb (),he ()⟩

theorem Bounds.map {L X Y : Region} {f : V → V} (h : Bounds L X) (hf : IsEmb f X Y) :
    Bounds (f '' L) Y := by
  obtain ⟨b,hb,he⟩ := h
  exact ⟨f ∘ b,hf.comp hb,by rw [image_comp,he]⟩

theorem Bounds.of_map {L X Y : Region} {f : V → V} (hf : IsDiff f X Y) (hl : L ⊆ X)
    (h : Bounds (f '' L) Y) : Bounds L X := by
  obtain ⟨g,hg,hinv,_⟩ := hf.inverse_exists
  have hs := h.map hg.toIsEmb
  rw [← image_comp, image_congr (show EqOn (g ∘ f) id L from fun _ hx => hinv (hl hx)),
    image_id] at hs
  exact hs

namespace Stereo

def r3 (x : V) := squareSum 0 3 x
def span (x : V) : V := pt (ht (r3 x)) 0 (amp (r3 x) * x 0)
  (amp (r3 x) * x 1) (amp (r3 x) * x 2)
def back (y : V) : V := pt (y 2 / (1+y 0)) (y 3 / (1+y 0)) (y 4 / (1+y 0)) 0 0

theorem r3_nonneg (x : V) : 0 ≤ r3 x := by rw [r3,sq3]; positivity

theorem span_emb : IsEmb span (disk 3) (sphere 4) := by
  have h : ContDiff ℝ ∞ r3 := by unfold r3; simp only [sq3]; fun_prop
  obtain ⟨a,b⟩ := smooth_rad h r3_nonneg
  refine ⟨?_,?_,back,?_,?_⟩
  · intro x hx
    refine ⟨pt_plane _ _ _ _ _,?_⟩
    change squareSum 0 5 (span x) = 1
    rw [span,sq5,← radius (r3_nonneg x)]
    conv_rhs => lhs; rhs; rw [r3,sq3]
    ring
  · apply SmoothOn.of_contDiff
    rw [← contDiffOn_univ]
    apply smooth_pt
    all_goals first | exact b.contDiffOn | exact contDiffOn_const | exact a.contDiffOn.mul (by fun_prop)
  · intro x hx
    have ht : 1 + span x 0 = amp (r3 x) := amp_eq (r3_nonneg x)
    rw [back,ht]
    change pt (amp (r3 x) * x 0 / _) (amp (r3 x) * x 1 / _)
      (amp (r3 x) * x 2 / _) 0 0 = _
    simp only [mul_div_cancel_left₀ _ (amp_pos (r3_nonneg x)).ne']
    exact unpack3 hx.1
  · let U : Region := {y | 0 < 1+y 0}
    have hd : ContDiff ℝ ∞ (fun y : V => 1+y 0) := by fun_prop
    have hu : IsOpen U := isOpen_lt continuous_const hd.continuous
    have hn : ∀ y ∈ U, 1+y 0 ≠ 0 := fun y h => (show 0 < 1+y 0 from h).ne'
    have hs : ContDiffOn ℝ ∞ back U := by
      apply smooth_pt
      all_goals first | exact contDiffOn_const | exact ContDiffOn.div (by fun_prop) hd.contDiffOn hn
    rintro _ ⟨x, _, rfl⟩
    have hx : 1 + span x 0 = amp (r3 x) := amp_eq (r3_nonneg x)
    exact ⟨U,hu,show 0 < 1+span x 0 by rw [hx]; exact amp_pos (r3_nonneg x),
      back,hs,fun _ _ => rfl⟩

theorem span_boundary {x : V} (hx : x ∈ sphere 2) :
    span x = pt 0 0 (x 0) (x 1) (x 2) := by
  norm_num [span, ht, amp, show r3 x = 1 from hx.2]

theorem span_image : span '' sphere 2 = belt := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [span_boundary hx]
    have h := hx.2
    change squareSum 0 3 x = 1 at h
    rw [sq3] at h
    exact ⟨⟨pt_plane _ _ _ _ _,by rw [squareSum02]; norm_num [pt],by rw [squareSum25]; exact h⟩,
      rfl,rfl⟩
  · intro hy
    let x := pt (y 2) (y 3) (y 4) 0 0
    have hx : x ∈ sphere 2 := by
      refine ⟨?_,?_⟩
      · intro j hj
        unfold x pt
        split_ifs <;> first | rfl | omega
      · change squareSum 0 3 x = 1
        rw [sq3]
        exact (squareSum25 y).symm.trans hy.1.2.2
    have e := unpack hy.1.1
    rw [hy.2.1,hy.2.2] at e
    exact ⟨x,hx,(span_boundary hx).trans e⟩

theorem belt_bounds : Bounds belt (sphere 4) := ⟨span,span_emb,span_image⟩

end Stereo

/-- Motion of 3-disks in a connected closed four-manifold, and the
uniqueness of any two closed product tubes of a given sphere. The
motion need only match images, without preserving coordinates. -/
structure NeighborhoodMotion : Prop where
  balls : ∀ {X : Four}, X.Closed → ∀ {b c : V → V}, IsEmb b (disk 3) X.pts →
    IsEmb c (disk 3) X.pts → ∃ d, IsDiff d X.pts X.pts ∧ d '' (b '' disk 3) = c '' disk 3
  tubes : ∀ {X : Four}, X.Closed → ∀ {f g : V → V}, IsEmb f cap X.pts →
    IsEmb g cap X.pts → f '' belt = g '' belt →
    ∃ d, IsDiff d X.pts X.pts ∧ d '' (f '' cap) = g '' cap

variable {X : Four}

theorem Tubed.unknotted_of_standard (K : Tubed X) (r : RoundInputs) (std : HandleFacts)
    (p : RelativePaste) (lp : HandleExtension) (c : X.Closed)
    (d : Diffeomorphic K.ext.pts handle) :
    Diffeomorphic X.pts (sphere 4) ∧ Bounds K.knot X.pts := by
  obtain ⟨f,hf,_,he⟩ := K.standard_pair r std p lp c d
  exact ⟨⟨f,hf⟩,Bounds.of_map hf K.knot_subset (he.symm ▸ Stereo.belt_bounds)⟩

theorem Tubed.standard_of_unknotted (K : Tubed X) (r : RoundInputs) (m : NeighborhoodMotion)
    (d : Diffeomorphic X.pts (sphere 4)) (h : Bounds K.knot X.pts) :
    Diffeomorphic K.ext.pts handle := by
  obtain ⟨S,hs,cs⟩ := r.sphereModel
  obtain ⟨f,hf⟩ := d
  have ef : IsDiff f X.pts S.pts := by rw [hs]; exact hf
  obtain ⟨b,hb,be⟩ := h.map ef.toIsEmb
  obtain ⟨c,hc,ce⟩ := Stereo.belt_bounds
  have ec : IsEmb c (disk 3) S.pts := by rw [hs]; exact hc
  obtain ⟨g,hg,ge⟩ := m.balls cs hb ec
  have he := hg.toIsEmb.on_image hb.maps.image_subset ge
  have e := he.image_edge 3
  rw [← hb.onto_image.image_edge 3,← hc.onto_image.image_edge 3,r.threeFace,be,ce] at e
  have ek : IsEmb Round.k cap S.pts := by rw [hs]; exact Round.k_emb
  have match_core : (g ∘ f ∘ K.tube) '' belt = Round.k '' belt := by
    rw [image_comp,image_comp,Round.k_belt]
    exact e
  have eg := hg.toIsEmb.comp (ef.toIsEmb.comp K.emb)
  obtain ⟨a,ha,ae⟩ := m.tubes cs eg ek match_core
  have i := ((ha.toIsEmb.on_image eg.maps.image_subset ae).image_inside 4)
  rw [← eg.onto_image.image_inside 4,← ek.onto_image.image_inside 4] at i
  have j := (ha.comp (hg.comp ef)).sdiff
    (show K.tube '' int4 cap ⊆ X.pts from (image_mono inside_subset).trans K.emb.maps.image_subset)
    (show (a ∘ g ∘ f) '' (K.tube '' int4 cap) = Round.k '' int4 cap by
      rw [image_comp,image_comp]
      rw [image_comp,image_comp] at i
      exact i)
  rw [← K.extPts,hs] at j
  exact Diffeomorphic.trans ⟨_,j⟩ (Diffeomorphic.symm ⟨_,Round.handle_cut r.capFace⟩)

end Brunnian.KnotUnits
