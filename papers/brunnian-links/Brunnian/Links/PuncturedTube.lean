module

public import Brunnian.Partner.LinkCut

/-! # Continuous radial projection and deformation to the seam of a punctured tube -/

@[expose] public section
noncomputable section
namespace Brunnian.PeripheralEnds
open Set Function KnotUnits
open Round Radial

def radiusToSeam (x : V) := √(Round.u x)
def toSeam (x : V) := shrink (radiusToSeam x)⁻¹ x
def pathToSeam (t : ℝ) (x : V) := shrink ((1 - t) * radiusToSeam x + t) (toSeam x)

theorem radius_pos {x : V} (h : x ∈ cap \ belt) : 0 < radiusToSeam x :=
  Real.sqrt_pos.mpr (norm_pos h)

theorem radius_le {x : V} (h : x ∈ cap \ belt) : radiusToSeam x ≤ 1 := by
  have e : radiusToSeam x ^ 2 = Round.u x := Real.sq_sqrt (u_nonneg _)
  nlinarith [show Round.u x ≤ 1 from h.1.2.1]

theorem seam_map : MapsTo toSeam (cap \ belt) seam := by
  intro z hz
  have e : radiusToSeam z ^ 2 = Round.u z := Real.sq_sqrt (u_nonneg _)
  refine ⟨scale_plane _ _ hz.1.1,?_,?_⟩
  · change Round.u (scale _ 1 z) = 1
    rw [scale_u,inv_pow,e,inv_mul_cancel₀ (norm_pos hz).ne']
  · change Round.v (scale _ 1 z) = 1
    rw [scale_v,one_pow,one_mul]
    exact hz.1.2.2

theorem path_maps {t : ℝ} (ht : t ∈ Times) : MapsTo (pathToSeam t) (cap \ belt) (cap \ belt) := by
  intro z hz
  have pos : 0 < (1 - t) * radiusToSeam z + t := by nlinarith [ht.1,radius_le hz,radius_pos hz]
  have le : (1 - t) * radiusToSeam z + t ≤ 1 := by nlinarith [ht.2,radius_le hz]
  exact parallel ⟨pos.le,le⟩ pos (seam_map hz)

theorem path_start {z : V} (hz : z ∈ cap \ belt) : pathToSeam 0 z = z := by
  simp [pathToSeam,toSeam,shrink,scale_scale,(radius_pos hz).ne']

theorem path_end (z : V) : pathToSeam 1 z = toSeam z := by simp [pathToSeam,shrink]

theorem radius_cont : Continuous radiusToSeam := by
  unfold radiusToSeam
  simp only [Round.u,squareSum02]
  fun_prop

theorem seam_cont : ContinuousOn toSeam (cap \ belt) :=
  Radial.continuous.comp_continuousOn
    ((radius_cont.continuousOn.inv₀ (fun _ h => (radius_pos h).ne')).prodMk continuousOn_id)

theorem path_cont {A : Body 3} {f : V → V} (c : ContinuousOn f A.pts)
    (h : MapsTo f A.pts (cap \ belt)) :
    Continuous (fun z : unitInterval × A.pts => pathToSeam z.1.val (f z.2.val)) := by
  have a : Continuous (fun z : unitInterval × A.pts => f z.2.val) :=
    c.domRestrict.comp continuous_snd
  have b := seam_cont.comp_continuous a (fun z => h z.2.property)
  have r := radius_cont.comp a
  apply Radial.continuous.comp
    (show Continuous (fun z : unitInterval × A.pts =>
      ((1 - z.1.val) * radiusToSeam (f z.2.val) + z.1.val,toSeam (f z.2.val))) from ?_)
  exact Continuous.prodMk (by fun_prop) b

end Brunnian.PeripheralEnds
