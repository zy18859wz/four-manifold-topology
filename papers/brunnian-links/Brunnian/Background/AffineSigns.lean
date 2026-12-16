module

public import Brunnian.Background.Disks
public import Brunnian.Marked.Permutation
public import Mathlib.LinearAlgebra.Determinant

/-! # Ordered positive affine charts have matching orientation -/

@[expose] public section
noncomputable section
namespace Brunnian

open Function Set Filter Topology

namespace Disks

variable {n : ℕ}

def firstCoordinates (hn : n ≤ 10) : V →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := x (Fin.castLE hn i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def planeVolume (hn : n ≤ 10) : AlternatingMap ℝ V ℝ (Fin n) :=
  Matrix.detRowAlternating.compLinearMap (firstCoordinates hn)

theorem volume_axis (hn : n ≤ 10) : planeVolume hn axis = 1 := by
  have h : Matrix.of (fun i : Fin n => firstCoordinates hn (axis i)) = 1 := by
    ext i j
    change (if j.val = i.val then (1 : ℝ) else 0) = _
    simp [Matrix.one_apply,Fin.ext_iff,eq_comm]
  change (Matrix.of (fun i : Fin n => firstCoordinates hn (axis i))).det = 1
  rw [h,Matrix.det_one]

theorem velocity_axis {x : V} (hx : x ∈ inside n (disk n)) (i : Fin n) :
    Velocity (disk n) x (axis i) := by
  let c (t : ℝ) := x + t • axis i
  have e : c 0 = x := by simp [c]
  have d : HasDerivAt c (axis i) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add x)
  refine ⟨c,e,d,?_⟩
  have h := inside_disk_iff.mp hx
  have p : ContinuousAt (fun t => squareSum 0 n (c t)) 0 :=
    (Relative.smooth_sum 0 n).continuous.continuousAt.comp d.continuousAt
  filter_upwards [p.eventually_lt (continuousAt_const (y := (1 : ℝ)))
    (by rw [e]; exact h.2)] with t ht
  refine ⟨fun j hj => ?_,ht.le⟩
  simp [c,axis,h.1 j hj,show j.val ≠ i.val by omega]

theorem disk_volume (hn : n ≤ 10) (x : V) (hx : x ∈ inside n (disk n)) :
    ∃ v : Fin n → V, (∀ i, Velocity (disk n) x (v i)) ∧ planeVolume hn v ≠ 0 :=
  ⟨axis,velocity_axis hx,by rw [volume_axis]; exact one_ne_zero⟩

theorem affine_frame (c : V) (s : ℝ) (n : ℕ) :
    frame n (fun x => c + s • x) = fun i => s • axis i := by
  funext i
  have d := ((((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_smul s).const_add c)
  simpa only [frame,Pi.smul_apply,one_smul] using d.deriv

theorem affine_positive (hn : n ≤ 10) (c : V) {s : ℝ} (hs : 0 < s) :
    0 < planeVolume hn (frame n (fun x => c + s • x)) := by
  rw [affine_frame,(planeVolume hn).map_smul_univ (fun _ => s) axis,volume_axis]
  simp only [smul_eq_mul,mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_pos hs _

theorem affine_sign (hn : n ≤ 10) (c d : V) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    SameSign n (disk n) (fun x => c + r • x) (fun x => d + s • x) :=
  ⟨fun _ => planeVolume hn,fun _ => continuousOn_const,disk_volume hn,
    mul_pos (affine_positive hn c hr) (affine_positive hn d hs)⟩

end Disks

namespace Marked

theorem standard_ordered_balls (D : Disks.Parametrized) : OrderedBalls := by
  intro ι _ L M
  obtain ⟨X,hX⟩ := body_of_path (manifold_disk (n := 3) (by decide) (by decide))
    (SphericalCharts.path_disk 3)
  have p := Disks.ordered (X := X) D (by decide)
    (a := fun i => (L.chart i).map) (b := fun i => (M.chart i).map)
  rw [hX] at p
  obtain ⟨C,_,s,H,h⟩ := p ⟨fun i => (L.chart i).emb,L.disjoint⟩
    ⟨fun i => (M.chart i).emb,M.disjoint⟩
    (fun i => Disks.affine_sign (by decide) _ _ (L.chart i).positive (M.chart i).positive)
  have t : sphere 2 ⊆ disk 3 \ C := by
    rw [← edge_disk 2]
    exact sdiff_subset_sdiff_right s
  exact ⟨H.relax t,h⟩

end Marked
end Brunnian
