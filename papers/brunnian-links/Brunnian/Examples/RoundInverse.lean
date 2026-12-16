module

public import Brunnian.Units.Main
public import Brunnian.Units.Meridian
public import Brunnian.Partner.LinkCut
public import Brunnian.Geometry.SmallBall

/-!
# The round two-knot

The two opposite hemispheres give a connected-sum diagram with the required
orientation germs. An explicit formula identifies the open complement with
the cylinder. Neither calculation needs any external input.
-/
@[expose] public section
noncomputable section
namespace Brunnian.Examples.RoundInverse
open Brunnian Brunnian.KnotUnits Brunnian.KnotUnits.Stereo
open Set Function

variable {M : Four} {K : Tubed M}

theorem round_ball {s : ℝ} (h : s ^ 2 = 1) (e : K.tube = Round.k) :
    FixedBall s K (ball s) := by
  refine ⟨?_,?_⟩
  · rw [CutsDisk, Tubed.knot, e, Round.k_belt]
    exact fun _ hx => core_iff h hx
  · obtain ⟨U,ho,eq⟩ := continuousOn_iff'.mp (smooth_ball s).continuousOn
      {y | Round.u y < 16/25} (isOpen_lt Round.smooth_u.continuous continuous_const)
    have h₀ : Round.u (ball s 0) < 16/25 := by
      norm_num [Round.u, squareSum02, ball, pt]
    refine ⟨U,ho,(eq.le ⟨h₀, Neck.disk_origin⟩).1,?_⟩
    intro x hx
    have hm : Round.u (ball s x) < 16/25 := (eq.ge hx).1
    rw [centerChart,e]
    exact (Round.k_ki ⟨(ball_emb h).maps hx.2,hm.le⟩).symm

def hemisphere_sum (hm : M.pts = sphere 4) : SumDiagram M.pts M.pts M.pts := by
  have hp : (1:ℝ)^2 = 1 := by norm_num
  have hn : (-1:ℝ)^2 = 1 := by norm_num
  refine ⟨ball 1,ball (-1),id,id,?_,?_,.incl sdiff_subset,.incl sdiff_subset,?_,?_⟩
  · rw [hm,sphere4_interior]; exact ball_emb hp
  · rw [hm,sphere4_interior]; exact ball_emb hn
  · rw [hm,image_id,image_id,opposite standard_round_inputs hp,
      opposite standard_round_inputs hn,union_hemi]
  · rw [hm,opposite standard_round_inputs hp,opposite standard_round_inputs hn,neg_neg]
    intro x hx y hy
    constructor
    · intro he
      change x = y at he
      subst y
      obtain ⟨z,hz,rfl⟩ := (equator hp).le (show x ∈ hemi 1 ∩ hemi (-1) from ⟨hy,hx⟩)
      exact ⟨z,hz,rfl,ball_eq _ _ hz⟩
    · rintro ⟨z,hz,rfl,rfl⟩
      exact ball_eq _ _ hz

theorem round_inverse (hm : M.pts = sphere 4) (e : K.tube = Round.k) :
    HasInverse K := by
  have hp := round_ball (s := 1) (by norm_num) e
  have hn := round_ball (s := -1) (by norm_num) e
  have knot : K.knot = belt := by rw [Tubed.knot,e,Round.k_belt]
  refine ⟨K,hemisphere_sum hm,?_,⟨hp.oriented,hn.oriented⟩,?_⟩
  · obtain ⟨x,hx⟩ := Stereo.span_image ▸
      (show (Stereo.span '' sphere 2).Nonempty from by
        obtain ⟨S,hs,_⟩ := sphere_body (n := 2) (by decide) (by decide)
        exact ⟨_,mem_image_of_mem Stereo.span (show S.base.val ∈ sphere 2 from hs ▸ S.base.property)⟩)
    have hi : (univ ∩ int4 cap).Nonempty :=
      ⟨x,mem_univ _,Round.belt_inside standard_shapes.capFace hx⟩
    obtain ⟨b,hb⟩ := small_ball isOpen_univ hi
    rw [univ_inter] at hb
    exact ⟨b,Motion.refl true M.pts ∅,hb,fun _ _ => rfl⟩
  · change Bounds ((id '' (K.knot \ ball 1 '' int4 (disk 4))) ∪
        (id '' (K.knot \ ball (-1) '' int4 (disk 4)))) M.pts
    rw [hm,knot,image_id,image_id]
    have sub := Round.belt_sphere
    have cut (s : ℝ) (hs : s^2 = 1) :
        belt \ ball s '' int4 (disk 4) = belt ∩ hemi (-s) := by
      rw [← opposite standard_round_inputs hs]
      ext x
      exact ⟨fun h => ⟨h.1,sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [cut 1 (by norm_num), cut (-1) (by norm_num),← inter_union_distrib_left,union_hemi,
      inter_eq_self_of_subset_left sub]
    exact Stereo.belt_bounds

theorem example_inverse :
    ∃ (M : Four) (K : Tubed M), M.pts = sphere 4 ∧ K.tube = Round.k ∧
      K.knot = belt ∧ HasInverse K := by
  obtain ⟨M,hm,cm⟩ := standard_round_inputs.sphereModel
  have ek : IsEmb Round.k cap M.pts := by rw [hm]; exact Round.k_emb
  have t : Tubes cap M.pts (fun _ : Unit => Round.k) :=
    ⟨fun _ => by rw [hm,sphere4_interior]; exact Round.k_emb,
      fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
  obtain ⟨A,_,ea,_,ca,ba⟩ := standard_link_cut cm t
  rw [drill_single] at ea
  simp only [iUnion_const] at ba
  let K : Tubed M := ⟨Round.k,ek,A,ea,ca,ba⟩
  exact ⟨M,K,hm,rfl,Round.k_belt,round_inverse hm rfl⟩

def normBy (c : ℝ) := Round.scale (√c)⁻¹ (√c)⁻¹
def out (x : V) := normBy (1 + Round.v x) x
def back (x : V) := normBy (Round.u x) x

theorem norm_u {c : ℝ} (hc : 0 < c) (x : V) :
    Round.u (normBy c x) = Round.u x / c := by
  rw [normBy, Round.scale_u, inv_pow, Real.sq_sqrt hc.le, div_eq_mul_inv, mul_comm]

theorem norm_v {c : ℝ} (hc : 0 < c) (x : V) :
    Round.v (normBy c x) = Round.v x / c := by
  rw [normBy, Round.scale_v, inv_pow, Real.sq_sqrt hc.le, div_eq_mul_inv, mul_comm]

theorem undo {c : ℝ} (hc : 0 < c) (x : V) :
    normBy c⁻¹ (normBy c x) = x := by
  rw [normBy, normBy, Round.scale_scale, Real.sqrt_inv, inv_inv,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', Round.scale_one]

theorem pos (x : V) : 0 < 1 + Round.v x := by linarith [Round.v_nonneg x]

theorem pos' {x : V} (hx : x ∈ sphere 4 \ belt) : 0 < Round.u x := by
  by_contra! h
  have eu : Round.u x = 0 := le_antisymm h (Round.u_nonneg x)
  have hv : Round.v x = 1 := by linarith [Round.sum hx.1]
  have h0 := eu
  rw [Round.u, squareSum02] at h0
  exact hx.2 ⟨⟨hx.1.1,le_trans eu.le zero_le_one,hv⟩,by nlinarith [sq_nonneg (x 1)],
    by nlinarith [sq_nonneg (x 0)]⟩

theorem lands : MapsTo out cylinder (sphere 4 \ belt) := by
  intro x hx
  have h : Round.u x = 1 := hx.2
  refine ⟨⟨Round.scale_plane _ _ hx.1, ?_⟩, ?_⟩
  · rw [Round.add_uv,out,norm_u (pos x),norm_v (pos x),h,← add_div,div_self (pos x).ne']
  · intro hm
    have hu : 0 < Round.u (out x) := by rw [out,norm_u (pos x),h]; exact one_div_pos.mpr (pos x)
    rw [Round.u,squareSum02,hm.2.1,hm.2.2] at hu
    norm_num at hu

theorem complement : Diffeomorphic (sphere 4 \ belt) cylinder := by
  have h₁ : MapsTo back (sphere 4 \ belt) cylinder := by
    intro x hx
    refine ⟨Round.scale_plane _ _ hx.1.1,?_⟩
    change Round.u (back x) = 1
    rw [back,norm_u (pos' hx),div_self (pos' hx).ne']
  have ho := (Round.smooth_root (X := cylinder) (contDiff_const.add Round.smooth_v)
    (fun x _ => pos x)).2
  have hb := (Round.smooth_root Round.smooth_u (fun _ hx => pos' hx)).2
  refine Diffeomorphic.symm ⟨out,⟨lands,Round.smooth_scale ho ho,back,?_,
    (Round.smooth_scale hb hb).mono lands.image_subset⟩,?_⟩
  · intro x hx
    rw [back,out,norm_u (pos x), show Round.u x = 1 from hx.2,one_div,undo (pos x)]
  · intro y hy
    refine ⟨back y,h₁ hy,?_⟩
    have h : 1 + Round.v y / Round.u y = (Round.u y)⁻¹ := by
      have nz := (pos' hy).ne'
      field_simp
      linarith [Round.sum hy.1]
    rw [out,back,norm_v (pos' hy),h,undo (pos' hy)]

theorem inhabited_both_sides :
    ∃ (M : Four) (K : Tubed M), M.pts = sphere 4 ∧ K.knot = belt ∧
      HasInverse K ∧ Diffeomorphic K.complement cylinder := by
  obtain ⟨M,K,hm,_,he,h⟩ := example_inverse
  refine ⟨M,K,hm,he,h,?_⟩
  rw [Tubed.complement,hm,he]
  exact complement

end Brunnian.Examples.RoundInverse
