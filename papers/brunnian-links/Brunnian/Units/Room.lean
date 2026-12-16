module

public import Brunnian.Units.Oriented
public import Brunnian.Units.Neck

/-!
# The summing ball inside the normal tube

Place the positive or negative hemisphere, as appropriate, into one
of the two cap charts. The remaining part of the normal tube corresponds
to exactly the opposite half of the neck. This comparison includes the
knot disk, its boundary, and the original marking.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits.Neck
open Set Function Stereo Partner

variable {X A : Four} {K : Tubed X} {s : ℝ} {a b u μ : V → V}

/-- Coordinates on a closed tube and on the ball inside it. -/
structure Placed (s : ℝ) (K : Tubed X) (a u b : V → V) : Prop where
  adapted : Adapted s a
  chart : IsDiff u (K.tube '' cap) (room s)
  atTube : EqOn (u ∘ K.tube) a cap
  emb : IsEmb b (disk 4) (K.tube '' cap)
  atBall : EqOn (u ∘ b) (ball s) (disk 4)

theorem place (K : Tubed X) (h : s^2 = 1) (c : Adapted s a) :
    ∃ u b, Placed s K a u b := by
  obtain ⟨t,ht,hl,_⟩ := K.emb.onto_image.inverse_exists
  let u := a ∘ t
  have hu : IsDiff u (K.tube '' cap) (room s) := c.chart.comp ht
  obtain ⟨v,hv,_,hr⟩ := hu.inverse_exists
  have eb := emb_target (ball_diff h).toIsEmb (hemi_room h)
  exact ⟨u,v ∘ ball s,c,hu,fun _ hx => congrArg a (hl hx),hv.toIsEmb.comp eb,
    fun _ hx => hr (eb.maps hx)⟩

theorem disk_origin : (0 : V) ∈ disk 4 :=
  ⟨fun _ _ => rfl,by norm_num [sq4]⟩

theorem tube_outside (r : RoundInputs) (C : Capping A μ K) :
    X.pts \ C.j '' int4 A.pts = K.tube '' cap := by
  have e : C.j '' int4 A.pts = int4 K.ext.pts := C.diff.image_inside 4
  rw [e,K.interior_eq r.capFace,sdiff_sdiff_right_self,inter_eq_right.mpr K.emb.maps.image_subset]

namespace Placed
variable (c : Placed s K a u b)

include c in
theorem core : u '' K.knot = belt := by
  rw [Tubed.knot,← image_comp,image_congr (c.atTube.mono belt_subset_cap),
    image_congr c.adapted.core,image_id]

include c in
theorem core_iff' {y : V} (hy : y ∈ K.tube '' cap) : y ∈ K.knot ↔ u y ∈ belt := by
  rw [← c.core]
  refine ⟨fun h => ⟨_,h,rfl⟩,?_⟩
  rintro ⟨z,hz,e⟩
  exact c.chart.inj (image_mono belt_subset_cap hz) hy e ▸ hz

include c in
theorem fixed_ball (h : s^2 = 1) : FixedBall s K b := by
  constructor
  · intro x hx
    rw [c.core_iff' (c.emb.maps hx),← comp_apply (f := u) (g := b),c.atBall hx]
    exact core_iff h hx
  · obtain ⟨U,ho,hu,he⟩ := c.adapted.germ
    obtain ⟨W,hw,eq⟩ := continuousOn_iff'.mp (smooth_ball s).continuousOn U ho
    have h0 : ball s 0 ∈ U := hu ((core_iff h disk_origin).mpr ⟨rfl,rfl⟩)
    refine ⟨W,hw,(eq.le ⟨h0,disk_origin⟩).1,?_⟩
    intro x hx
    obtain ⟨hk,ha⟩ := he _ ⟨(eq.ge hx).1,(ball_emb h).maps hx.2⟩
    apply c.chart.inj (c.emb.maps hx.2) (show centerChart s K x ∈ K.tube '' cap from ⟨_,hk,rfl⟩)
    exact (c.atBall hx.2).trans ((c.atTube hk).trans ha).symm

include c in
theorem ball_inside (r : RoundInputs) (h : s^2 = 1) :
    b '' disk 4 ⊆ K.tube '' int4 cap := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz,he⟩ := c.emb.maps hx
  refine ⟨z,?_,he⟩
  by_contra hn
  have hs : z ∈ seam := r.capFace.le ⟨hz,hn⟩
  have eq : plug s z = ball s x := by
    rw [← c.adapted.seamEq _ hs,← c.atTube hz,comp_apply,he]
    exact c.atBall hx
  exact disjoint_left.mp (plug_disjoint h) ⟨z,seam_subset_handle hs,eq⟩ (ball_maps h hx)

include c in
theorem protected_part (r : RoundInputs) (h : s^2 = 1) (C : Capping A μ K) :
    Disjoint (K.knot ∪ b '' disk 4) (C.j '' A.pts) := by
  rw [C.diff.image,K.extPts]
  exact Disjoint.mono_left (union_subset (image_mono (Round.belt_inside r.capFace))
    (c.ball_inside r h)) disjoint_sdiff_right

include c in
theorem side_diff (r : RoundInputs) (h : s^2 = 1) :
    IsDiff u (K.tube '' cap \ b '' int4 (disk 4)) (side s) := by
  rw [← side_eq r h]
  apply c.chart.sdiff ((image_mono inside_subset).trans c.emb.maps.image_subset)
  rw [← image_comp,image_congr (c.atBall.mono inside_subset)]

include c in
theorem knot_side (r : RoundInputs) (h : s^2 = 1) :
    u '' (K.knot \ b '' int4 (disk 4)) = belt ∩ side s := by
  have sub : K.knot ⊆ K.tube '' cap := image_mono belt_subset_cap
  have eq : K.knot \ b '' int4 (disk 4) = K.knot ∩ (K.tube '' cap \ b '' int4 (disk 4)) :=
    Set.ext fun _ => ⟨fun hx => ⟨hx.1,sub hx.1,hx.2⟩, fun hx => ⟨hx.1,hx.2.2⟩⟩
  rw [eq,c.chart.inj.image_inter sub sdiff_subset,c.core,(c.side_diff r h).image]

include c in
theorem seam (C : Capping A μ K) (hm : Marking A μ) (x : V) (hx : x ∈ bd4 A.pts) :
    u (C.j x) = plug s (μ x) := by
  rw [C.matchFace x hx]
  exact (c.atTube (seam_subset_cap (hm.maps hx))).trans (c.adapted.seamEq _ (hm.maps hx))

end Placed
end Brunnian.KnotUnits.Neck
