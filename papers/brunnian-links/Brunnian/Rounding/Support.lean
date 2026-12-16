module

public import Brunnian.Rounding.Track
public import Brunnian.Rounding.Regular
public import Brunnian.Geometry.ExtendMotion

/-!
# A supported motion in the containing manifold

A compact closed box has a smaller active open window. Extend the
motion and its inverse by the identity using the closed complement
of that window. This retains a bound on the support at every time.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend

open Set Function

variable {N K X Y R U O W : Region} {s d D : ℝ} {f : V → V}

theorem supported (H : Motion false X R)
    (cx : IsClosed X) (cy : IsClosed Y) (cov : X ∪ Y = N)
    (sub : R ⊆ X) (meet : X ∩ Y ⊆ R) (hy : N \ K ⊆ Y) :
    ∃ J : Motion false N (N \ K), EqOn J.last H.last X := by
  have p : EqOn H.F id (TrackSpace (X ∩ Y)) := fun _ hz => H.fixed _ hz.1 _ (meet hz.2)
  have q : EqOn H.G id (TrackSpace (X ∩ Y)) :=
    fun _ hz => (H.symm sub).fixed _ hz.1 _ (meet hz.2)
  obtain ⟨A,a,ax,ay⟩ := H.forward.glue cx cy cov p
  obtain ⟨B,b,bx,by'⟩ := H.backward.glue cx cy cov q
  have u : TrackSpace N = TrackSpace X ∪ TrackSpace Y := by
    rw [← cov,TrackSpace,prod_union]
  have hl : LeftInvOn B A (TrackSpace N) := by
    rw [u]
    rintro z (hz|hz)
    · rw [ax hz,bx (H.forward.maps hz),H.left hz]
    · rw [ay hz,id_eq,by' hz,id_eq]
  have hr : LeftInvOn A B (TrackSpace N) := by
    rw [u]
    rintro z (hz|hz)
    · rw [bx hz,ax (H.backward.maps hz),H.right hz]
    · rw [by' hz,id_eq,ay hz,id_eq]
  have h0 : ∀ x ∈ N, A (0,x) = (0,x) := by
    rw [← cov]
    rintro x (hx|hx)
    · exact (ax ⟨left_mem_Icc.mpr zero_le_one,hx⟩).trans (H.start x hx)
    exact ay ⟨left_mem_Icc.mpr zero_le_one,hx⟩
  exact ⟨⟨A,B,a,b,hl,hr,h0,fun _ ht _ h => ay ⟨ht,hy h⟩⟩,
    fun _ hx => congrArg Prod.snd (ax ⟨right_mem_Icc.mpr zero_le_one,hx⟩)⟩

theorem box_mono (s : ℝ) (h : d ≤ D) : box s d ⊆ box s D :=
  fun _ hz => ⟨hz.1,hz.2.1.trans h,hz.2.2.trans h⟩

theorem box_window (s : ℝ) (h : d < D) : box s d ⊆ plane 3 ∩ window s D :=
  fun _ hz => ⟨hz.1,hz.2.1.trans_lt h,hz.2.2.trans_lt h⟩

theorem window_image (hw : IsOpen W)
    (h : IsDiff f (plane 3 ∩ O) (N ∩ W)) (o : box s d ⊆ O) :
    ∃ U : Region, IsOpen U ∧ f '' (plane 3 ∩ window s d) = N ∩ U := by
  obtain ⟨U,hu,g⟩ := h.post_open (window_open s d)
  have e : (plane 3 ∩ O) ∩ window s d = plane 3 ∩ window s d :=
    Set.ext fun _ => ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,o (window_sub _ _ a)⟩,a.2⟩⟩
  exact ⟨_,hw.inter hu,by rw [← inter_assoc,← e,g.image]⟩

theorem chart_motion (hs : s^2 = 1) (hd : d ≤ D) (hD : D < 1)
    (cn : IsClosed N) (hw : IsOpen W)
    (h : IsDiff f (plane 3 ∩ O) (N ∩ W)) (o : box s D ⊆ O)
    (H : Motion false (box s D) (box s D \ window s d)) :
    ∃ J : Motion false N (N \ f '' box s d), EqOn (J.last ∘ f) (f ∘ H.last) (box s D) := by
  obtain ⟨U,hu,he⟩ := window_image hw h ((box_mono _ hd).trans o)
  have b : box s D ⊆ plane 3 ∩ O := fun _ hx => ⟨hx.1,o hx⟩
  have g := h.toIsEmb.on_image b rfl
  have cx := (compact_box hs hD).image_of_continuousOn g.smooth.continuousOn
  have sub : f '' box s D ⊆ N := (image_mono b).trans
    (h.maps.image_subset.trans inter_subset_left)
  have small : N ∩ U ⊆ f '' box s d := he.ge.trans (image_mono (window_sub _ _))
  have cov : f '' box s D ∪ (N \ U) = N := by
    refine Subset.antisymm (union_subset sub sdiff_subset) (fun x hx => ?_)
    by_cases a : x ∈ U
    · exact Or.inl (image_mono (box_mono _ hd) (small ⟨hx,a⟩))
    exact Or.inr ⟨hx,a⟩
  have meet : f '' box s D ∩ (N \ U) ⊆ f '' (box s D \ window s d) := by
    rintro _ ⟨⟨z,hz,rfl⟩,m⟩
    exact ⟨_,⟨hz,fun a => m.2 (he.le ⟨z,⟨hz.1,a⟩,rfl⟩).2⟩,rfl⟩
  obtain ⟨P,hp⟩ := H.transport g sdiff_subset rfl
  obtain ⟨J,hj⟩ := supported P cx.isClosed (cn.sdiff hu) cov (image_mono sdiff_subset)
    meet (show N \ f '' box s d ⊆ N \ U from
      fun _ a => ⟨a.1,fun k => a.2 (small ⟨a.1,k⟩)⟩)
  exact ⟨J,fun _ hz => (hj (mem_image_of_mem f hz)).trans (hp hz)⟩

end Brunnian.Bing.Bend
