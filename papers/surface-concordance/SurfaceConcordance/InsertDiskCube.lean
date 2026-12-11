import SurfaceConcordance.InsertDiskChart
import Mathlib.Topology.UrysohnsLemma

/-! Compress a difference of two maps supported in a cube to any
neighbourhood of its centre, by an explicit relative homotopy. -/
noncomputable section
namespace SurfaceConcordance.Sphere.Disk
open Set Topology Metric
open scoped Classical
set_option maxHeartbeats 600000

def mid : Box := fun _ => ⟨1/2,by constructor <;> norm_num⟩

theorem mid_off : mid ∉ Cube.boundary (Fin 3) := by
  rintro ⟨i,h|h⟩
  · have : (1:ℝ)/2 = 0 := congrArg Subtype.val h
    norm_num at this
  · have : (1:ℝ)/2 = 1 := congrArg Subtype.val h
    norm_num at this

theorem bd_dist (z : Box) (hz : z ∈ Cube.boundary (Fin 3)) : dist z mid = 1/2 := by
  obtain ⟨i,hi⟩ := hz
  rw [dist_pi_eq_iff (by norm_num : (0:ℝ)<1/2)]
  constructor
  · use i
    rcases hi with h|h <;> rw [h] <;> simp [mid,Subtype.dist_eq,Real.dist_eq] <;> norm_num
  · intro j
    change dist (z j : ℝ) (1/2) ≤ 1/2
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [(z j).property.1,(z j).property.2]

variable (r : ℝ)

def stretch (hr : 0 < r) : C(Box,Box) := by
  let y (z : Box) (i : Fin 3) := (1:ℝ)/2 + ((z i:ℝ) - 1/2)/(2 * max (dist z mid) r)
  have mem (z : Box) (i : Fin 3) : y z i ∈ Set.Icc (0:ℝ) 1 := by
    have h := (dist_pi_le_iff (dist_nonneg (x:=z) (y:=mid))).mp le_rfl i
    change dist (z i:ℝ) (1/2) ≤ _ at h
    rw [Real.dist_eq,abs_le] at h
    have hm := le_max_left (dist z mid) r
    have hp : 0 < 2 * max (dist z mid) r := by positivity
    have l : -(1:ℝ)/2 ≤ ((z i:ℝ) - 1/2)/(2 * max (dist z mid) r) := by
      rw [le_div_iff₀ hp]; linarith
    have u : ((z i:ℝ) - 1/2)/(2 * max (dist z mid) r) ≤ 1/2 := by
      rw [div_le_iff₀ hp]; linarith
    change 0 ≤ y z i ∧ y z i ≤ 1
    unfold y
    constructor <;> linarith
  refine ⟨fun z i => ⟨y z i,mem z i⟩,continuous_pi fun i => Continuous.subtype_mk ?_ _⟩
  unfold y
  exact continuous_const.add (((continuous_subtype_val.comp (continuous_apply i)).sub continuous_const).div
    (continuous_const.mul ((continuous_id.dist continuous_const).max continuous_const))
      (fun z => ne_of_gt (by change 0 < 2 * max (dist z mid) r; positivity)))

theorem stretch_boundary (hr : 0 < r) (lt : r < 1/2) (z : Box) (h : z ∈ Cube.boundary (Fin 3)) :
    stretch r hr z = z := by
  funext i
  apply Subtype.ext
  change (1:ℝ)/2 + ((z i:ℝ)-1/2)/(2 * max (dist z mid) r) = _
  rw [bd_dist z h,max_eq_left lt.le]
  ring

theorem stretch_hits (hr : 0 < r) (z : Box) (h : r ≤ dist z mid) :
    stretch r hr z ∈ Cube.boundary (Fin 3) := by
  have pos := hr.trans_le h
  obtain ⟨⟨i,hi⟩,_⟩ := (dist_pi_eq_iff pos).mp (rfl : dist z mid = dist z mid)
  change dist (z i:ℝ) (1/2) = _ at hi
  rw [Real.dist_eq] at hi
  refine ⟨i,?_⟩
  rcases le_total (z i:ℝ) (1/2) with a|a
  · left
    apply Subtype.ext
    change (1:ℝ)/2 + ((z i:ℝ)-1/2)/(2 * max (dist z mid) r) = 0
    rw [abs_of_nonpos (sub_nonpos.mpr a)] at hi
    rw [max_eq_left h]
    field_simp
    linarith
  · right
    apply Subtype.ext
    change (1:ℝ)/2 + ((z i:ℝ)-1/2)/(2 * max (dist z mid) r) = 1
    rw [abs_of_nonneg (sub_nonneg.mpr a)] at hi
    rw [max_eq_left h]
    field_simp
    linarith

def lerp (f g : C(Box,Box)) (t : C(I × Box,I)) : C(I × Box,Box) where
  toFun u i := Set.Icc.convexComb (f u.2 i) (g u.2 i) (t u)
  continuous_toFun := by
    apply continuous_pi
    intro i
    unfold Set.Icc.convexComb
    fun_prop

theorem lerp_zero (f g : C(Box,Box)) (t : C(I × Box,I)) (u : I × Box) (h : t u = 0) :
    lerp f g t u = f u.2 := by
  funext i
  change Set.Icc.convexComb (f u.2 i) (g u.2 i) (t u) = _
  rw [h,Set.Icc.convexComb_zero]

theorem lerp_one (f g : C(Box,Box)) (t : C(I × Box,I)) (u : I × Box) (h : t u = 1) :
    lerp f g t u = g u.2 := by
  funext i
  change Set.Icc.convexComb (f u.2 i) (g u.2 i) (t u) = _
  rw [h,Set.Icc.convexComb_one]

theorem lerp_fix (f g : C(Box,Box)) (t : C(I × Box,I)) (u : I × Box) (h : f u.2 = g u.2) :
    lerp f g t u = g u.2 := by
  funext i
  change Set.Icc.convexComb (f u.2 i) (g u.2 i) (t u) = _
  rw [h,Set.Icc.convexComb_eq]

end SurfaceConcordance.Sphere.Disk
