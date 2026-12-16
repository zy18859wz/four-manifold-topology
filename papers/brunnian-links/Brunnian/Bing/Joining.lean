module

public import Brunnian.Bing.Interval

/-!
# A boundary handle joining two balls

At a single attaching disk, planar Schönflies and coning identify a ball
with a product cylinder extending the prescribed parametrization. The two
end cylinders and the central handle can then be pasted explicitly.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function Cylinder

/-- End-disk form of the two-dimensional Schönflies theorem. Extend the
boundary circle map over the complementary disk of the sphere, then cone
the resulting boundary homeomorphism between the two convex bodies. -/
def EndSchoenflies : Prop :=
  ∀ {f : V → V}, IsEmb f (disk 2) (sphere 2) → ∀ {s : ℝ}, s^2 = 1 →
    ∃ g, TopIso g bar (disk 3) ∧ EqOn (g ∘ panel s) f (disk 2)

/-- A product handle meets a ball precisely in one of its end disks
and the attaching disk is contained in the boundary of the ball. -/
structure EndFace (N : Region) (b h : V → V) (s : ℝ) : Prop where
  ball : IsEmb b (disk 3) N
  bridge : IsEmb h bar N
  meet : h '' bar ∩ b '' disk 3 = (h ∘ panel s) '' disk 2
  face : (h ∘ panel s) '' disk 2 ⊆ b '' sphere 2

structure Attachment (N : Region) (b c h : V → V) : Prop where
  front : EndFace N b h 1
  back : EndFace N c h (-1)
  apart : Disjoint (b '' disk 3) (c '' disk 3)

def hull (b c h : V → V) : Region := h '' bar ∪ b '' disk 3 ∪ c '' disk 3

def boundary (b c h : V → V) : Region :=
  (b '' sphere 2 \ (h ∘ panel 1) '' openDisk) ∪
  (c '' sphere 2 \ (h ∘ panel (-1)) '' openDisk) ∪ h '' lateral

def corners (h : V → V) : Region :=
  (h ∘ panel 1) '' sphere 1 ∪ (h ∘ panel (-1)) '' sphere 1

variable {N : Region} {b c h : V → V} {s : ℝ}

theorem EndFace.extend (e : EndFace N b h s) (S : EndSchoenflies) (hs : s^2 = 1) :
    Homeomorphic bar (disk 3) ∧
      ∃ f, TopIso f (side s) (b '' disk 3) ∧ EqOn h f (bar ∩ side s) := by
  obtain ⟨u,hu,ul,ur⟩ := e.ball.onto_image.inverse_exists
  have ib : (h ∘ panel s) '' disk 2 ⊆ b '' disk 3 :=
    e.face.trans (image_mono (sphere_disk_subset 2))
  have hb : IsEmb (h ∘ panel s) (disk 2) (b '' disk 3) :=
    (e.bridge.comp (panel_emb hs)).restrict Subset.rfl (mapsTo_iff_image_subset.mpr ib)
  have hf : IsEmb (u ∘ h ∘ panel s) (disk 2) (sphere 2) := by
    apply (hu.toIsEmb.comp hb).restrict Subset.rfl
    intro p hp
    obtain ⟨x,hx,hpx⟩ := e.face ⟨p,hp,rfl⟩
    rw [comp_apply,← hpx,ul (sphere_disk_subset 2 hx)]
    exact hx
  obtain ⟨g,hg,ey⟩ := S hf (s := -s) (by rw [neg_sq,hs])
  obtain ⟨v,hv,vl,_⟩ := (next_diff s).inverse_exists
  refine ⟨hg.homeomorphic,_,(e.ball.onto_image.top.comp hg).comp hv.top,?_⟩
  rw [overlap hs]
  rintro _ ⟨x,hx,rfl⟩
  have ev : v (panel s x) = panel (-s) x := by
    nth_rw 1 [← end_panel s x]
    exact vl (panel_maps (s := -s) (by rw [neg_sq,hs]) hx)
  change h (panel s x) = b (g (v (panel s x)))
  rw [ev,show g (panel (-s) x) = u (h (panel s x)) from ey hx]
  exact (ur (hb.maps hx)).symm

theorem EndFace.overlap_image (e : EndFace N b h s) (hs : s^2 = 1) :
    h '' (bar ∩ side s) = h '' bar ∩ b '' disk 3 := by
  rw [overlap hs,e.meet,image_comp]

theorem Attachment.sub (a : Attachment N b c h) : hull b c h ⊆ N :=
  union_subset (union_subset a.front.bridge.maps.image_subset a.front.ball.maps.image_subset)
    a.back.ball.maps.image_subset

theorem Attachment.compact (a : Attachment N b c h) : IsCompact (hull b c h) :=
  ((compact_bar.image_of_continuousOn a.front.bridge.smooth.continuousOn).union
    ((compact_disk 3).image_of_continuousOn a.front.ball.smooth.continuousOn)).union
      ((compact_disk 3).image_of_continuousOn a.back.ball.smooth.continuousOn)

theorem Attachment.ball (a : Attachment N b c h) (S : EndSchoenflies) :
    Homeomorphic (disk 3) (hull b c h) := by
  obtain ⟨⟨diskHomeo⟩,f,hf,ef⟩ := a.front.extend S (by norm_num)
  obtain ⟨_,g,hg,eg⟩ := a.back.extend S (by norm_num)
  obtain ⟨p,hp,ep,_⟩ := TopIso.join a.front.bridge.onto_image.top hf compact_bar
    (compact_side _) ef (a.front.overlap_image (by norm_num)) rfl rfl
  have dom : (bar ∪ side 1) ∩ side (-1) = bar ∩ side (-1) := by
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp Cylinder.apart,union_empty]
  have ran : (h '' bar ∪ b '' disk 3) ∩ c '' disk 3 = h '' bar ∩ c '' disk 3 := by
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp a.apart,union_empty]
  have eq : EqOn p h (bar ∩ side (-1)) := ep.mono inter_subset_left
  obtain ⟨q,hq,_,_⟩ := TopIso.join hp hg (compact_bar.union (compact_side _))
    (compact_side _) (by rw [dom]; exact eq.trans eg)
    (by rw [dom,ran,image_congr eq]; exact a.back.overlap_image (by norm_num)) rfl rfl
  exact ⟨(diskHomeo.symm.trans triple.homeo).trans hq.homeo⟩

theorem boundary_sub (b c h : V → V) : boundary b c h ⊆ hull b c h := by
  rintro x ((hx|hx)|hx)
  · exact Or.inl (Or.inr (image_mono (sphere_disk_subset 2) hx.1))
  · exact Or.inr (image_mono (sphere_disk_subset 2) hx.1)
  · exact Or.inl (Or.inl (image_mono lateral_sub hx))

theorem corners_sub (b c h : V → V) : corners h ⊆ boundary b c h := by
  rintro x (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
  · exact Or.inr ⟨_,⟨1,by norm_num,p,hp,rfl⟩,rfl⟩
  · exact Or.inr ⟨_,⟨-1,by norm_num,p,hp,rfl⟩,rfl⟩

end Brunnian.Bing
