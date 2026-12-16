module

public import Brunnian.Geometry.Cone
public import Brunnian.Bing.Bicollars
public import Brunnian.Background.Disks
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Coordinates for neighborhoods of spanning disks

The axis perpendicular to the flat disk is coordinate 3. The parameter
space for an open bicollar is the intersection of an open cylinder
with a four-plane. Both halves of this parameter space are convex.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bicollar
open Set Function Partner SphericalCharts
open scoped ContDiff

def proj (n : ℕ) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := selectPlane n
    map_add' := by
      intro x y
      funext i
      simp [selectPlane]
      split <;> simp
    map_smul' := by
      intro t y
      funext i
      simp [selectPlane] }

theorem mem (n : ℕ) (x : V) : proj n x ∈ plane n := selectPlane_mem _ _
theorem fixed {n : ℕ} {x : V} (hx : x ∈ plane n) : proj n x = x := selectPlane_eq hx

def vertical : V := fun i => if i = 3 then 1 else 0

theorem split (x : V) : proj 4 x = proj 3 x + x 3 • vertical := by
  change selectPlane 4 x = selectPlane 3 x + x 3 • vertical
  funext i
  by_cases h : i = 3
  · subst i
    simp [vertical,selectPlane]
  have e : i.val < 4 ↔ i.val < 3 := by omega
  simp [selectPlane,vertical,h,e]

def rho (x : V) := ‖euclid (proj 3 x)‖

theorem rho_sq (x : V) : rho x ^ 2 = squareSum 0 3 x := by
  rw [rho,norm_plane (mem 3 x)]
  change squareSum 0 3 (selectPlane 3 x) = _
  rw [KnotUnits.Stereo.sq3,KnotUnits.Stereo.sq3]
  rfl

theorem rho_square (x : V) : rho x ^ 2 = squareSum 0 3 (proj 3 x) :=
  norm_plane (mem 3 x)

theorem rho_le (x : V) : rho x ≤ 1 ↔ squareSum 0 3 x ≤ 1 := by
  rw [← rho_sq]
  have h : 0 ≤ rho x := norm_nonneg _
  constructor <;> intro h' <;> nlinarith

theorem rho_lt (x : V) : rho x < 1 ↔ squareSum 0 3 x < 1 := by
  rw [← rho_sq]
  have h : 0 ≤ rho x := norm_nonneg _
  constructor <;> intro h' <;> nlinarith

theorem continuous_rho : Continuous rho := by unfold rho; fun_prop

theorem proj_disk {x : V} (h : rho x ≤ 1) : proj 3 x ∈ disk 3 := by
  refine ⟨mem _ _,?_⟩
  rw [← rho_square,rho_sq]
  exact (rho_le x).mp h

theorem solid : Convex ℝ {x | rho x ≤ 1} := by
  let p := euclid.toLinearEquiv.toLinearMap.comp (proj 3).toLinearMap
  have e : {x | rho x ≤ 1} = p ⁻¹' Metric.closedBall 0 1 := by
    ext x
    rw [mem_preimage,Metric.mem_closedBall,dist_zero_right]
    rfl
  rw [e]
  exact (convex_closedBall _ _).linear_preimage p

theorem unique_solid : UniqueDiffOn ℝ {x | rho x ≤ 1} := by
  refine uniqueDiffOn_convex solid ?_
  have ho := isOpen_lt continuous_rho (continuous_const (y := (1 : ℝ)))
  exact ⟨0,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (ho.mem_nhds (by simp [rho])) (fun _ h => le_of_lt h))⟩

def slab (c : ℝ) := plane 4 ∩ {x : V | rho x < 1 ∧ x 3 ∈ Ioo (-c) c}

theorem slab_convex (c : ℝ) : Convex ℝ (slab c) := by
  let p := euclid.toLinearEquiv.toLinearMap.comp (proj 3).toLinearMap
  let q : V →L[ℝ] ℝ := ContinuousLinearMap.proj 3
  have hc : Convex ℝ (plane 4) := by
    intro x hx y hy a b _ _ _ i hi
    simp [hx i hi,hy i hi]
  have e : slab c = plane 4 ∩ (p ⁻¹' Metric.ball 0 1 ∩ q ⁻¹' Ioo (-c) c) := by
    ext x
    simp only [slab,mem_inter_iff,mem_ofPred_eq,mem_preimage,Metric.mem_ball,dist_zero_right]
    rfl
  rw [e]
  exact hc.inter (((convex_ball _ _).linear_preimage p).inter
    ((convex_Ioo _ _).linear_preimage q.toLinearMap))

theorem zero_mem {c : ℝ} (hc : 0 < c) : (0 : V) ∈ slab c :=
  ⟨fun _ _ => rfl,by simp [rho],by simpa⟩

theorem simple {c : ℝ} (hc : 0 < c) : IsSimplyConnected (slab c) := by
  let _ := (slab_convex c).contractibleSpace ⟨_,zero_mem hc⟩
  exact inferInstanceAs (SimplyConnectedSpace ↥(slab c))

theorem slab_open (c : ℝ) :
    IsOpen {x : V | rho x < 1 ∧ x 3 ∈ Ioo (-c) c} :=
  (isOpen_lt continuous_rho continuous_const).inter (isOpen_Ioo.preimage (continuous_apply _))

end Brunnian.Bicollar
