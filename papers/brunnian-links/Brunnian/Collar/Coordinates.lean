module

public import Brunnian.Collar.Annulus
public import Brunnian.Collar.Compression

/-! # A concentric product collar with prescribed boundary coordinates -/

@[expose] public section
noncomputable section
namespace Brunnian.SmoothCollar

open Set Function Partner
open scoped ContDiff

variable {X : Four} (d : SmoothCollar X) {a : ℝ} {l μ : V → V}

def place (a : ℝ) (l : V → V) (x : V) := d.c (depth a x,l (direction x))

def recover (a : ℝ) (μ : V → V) (y : V) := dilate (scale a (d.ht y)) (μ (d.foot y))

theorem recover_smooth (a : ℝ) (h : Marking X μ) : SmoothOn (d.recover a μ) d.strip := by
  have g : ContDiff ℝ ∞ (scale a) := by unfold scale; fun_prop
  exact smooth_dilate ((SmoothOn.of_contDiff g).comp d.smooth_ht (mapsTo_univ _ _))
    (h.smooth.comp d.smooth_foot (fun _ b => (d.coords b).2))

theorem place_diff (pos : 0 < a) (le : a ≤ 1) (h : IsDiff l seam (bd4 X.pts)) :
    IsDiff (d.place a l) annulus (d.short a) := by
  obtain ⟨μ,m,left,_⟩ := h.inverse_exists
  have t : MapsTo (fun x => (depth a x,l (direction x))) annulus (Icc 0 a ×ˢ bd4 X.pts) :=
    fun _ hx => ⟨depth_mem pos hx,h.maps (angle hx)⟩
  have u := t.mono_right (short_domain le)
  have sm := Bing.smooth_pair (smooth_depth a)
    (h.smooth.comp smooth_angle (fun _ hx => angle hx))
  have e : MapsTo (d.place a l) annulus (d.short a) :=
    fun _ hx => mem_image_of_mem _ (t hx)
  refine ⟨⟨e,d.smooth.comp sm u,d.recover a μ,?_,
    (d.recover_smooth a m).mono (e.image_subset.trans (image_mono (short_domain le)))⟩,?_⟩
  · intro x hx
    obtain ⟨p,q⟩ := d.at_height (show depth a x ∈ Times from (u hx).1) (h.maps (angle hx))
    rw [recover,place,p,q,left (angle hx)]
    exact scale_depth pos hx
  · rintro _ ⟨⟨s,z⟩,hz,rfl⟩
    obtain ⟨v,hv,rfl⟩ := h.onto hz.2
    obtain ⟨k,p,q⟩ := at_scale pos (show s ∈ Icc 0 a from hz.1) hv
    exact ⟨_,k,by rw [place,p,q]⟩

theorem place_outer (a : ℝ) (h : IsDiff l seam (bd4 X.pts)) :
    EqOn (d.place a l) l seam := by
  intro x hx
  rw [place,depth,direction,(seam_iff.mp hx).2,sub_self,mul_zero,inv_one,dilate_one,id_eq]
  exact d.zero _ (h.maps hx)

theorem place_inner (a : ℝ) (h : Marking X μ) (left : LeftInvOn l μ (bd4 X.pts))
    {x : V} (hx : x ∈ bd4 X.pts) :
    d.place a l (dilate (1/2) (μ x)) = d.c (a,x) := by
  have hr : rad (dilate (1/2) (μ x)) = 1/2 := by
    rw [rad_dilate (by norm_num),(seam_iff.mp (h.maps hx)).2,mul_one]
  rw [place,depth,direction,hr,inv_dilate (by norm_num),left hx,
    show 2*a*(1-1/2) = a by ring]

end Brunnian.SmoothCollar
