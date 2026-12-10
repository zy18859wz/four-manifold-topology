import EmbeddedSurfaces.Geometry.SeedDiskNeighborhood
import EmbeddedSurfaces.Geometry.SeedCut

/-! Bicollars of the *whole* compressing disks in the bounded equatorial solid.
The transverse coordinate increases with the first affine coordinate. -/
noncomputable section
open Set Topology
namespace EmbeddedSurfaces.Geometry.Seed.DiskBicollar
variable {g : ℕ} (i : Fin g)

/-- Use exactly the axial width of the annuli used in the preliminary surgery. -/
def width := DiskChart.band i
theorem width_pos : 0 < width i := DiskChart.band_pos i
theorem width_le : width i ≤ 1 := (DiskChart.band_lt i).le
def interval := Ioo (-(width i)) (width i)

/-- Chart membership only depends on the first disk coordinate. Each disk
point therefore inherits the full chart width from a point on its rim. -/
theorem source_full (t : ℝ) (ht : t ∈ interval i) (w : closedDisk) :
    (t,w.val) ∈ (DiskChart.chart i).source := by
  have hw := w.property
  change w.val.1^2 + w.val.2^2 ≤ 1 at hw
  have hs : 0 ≤ 1-w.val.1^2 := by linarith [sq_nonneg w.val.2]
  let z := Cycles.circle w.val.1 (Real.sqrt (1-w.val.1^2)) (by rw [Real.sq_sqrt hs]; ring)
  have hb := DiskChart.band_mem i z t 0
    (Metric.mem_ball.mpr (by rw [Real.dist_0_eq_abs]; exact abs_lt.mpr ht))
    (Metric.mem_ball_self (DiskChart.band_pos i))
  change DiskChart.ok i t ∧ 0 < DiskChart.mulFactor i t (DiskChart.ord i t ((1+0)*(z:ℂ).re)) at hb
  change DiskChart.ok i t ∧ 0 < DiskChart.mulFactor i t (DiskChart.ord i t w.val.1)
  simpa only [add_zero,one_mul,z,Cycles.circle] using hb

def strip (J : Set ℝ) : Set (body g) :=
  {p | p.val ∈ (DiskChart.chart i).target ∧ p.val.1 - center i ∈ J}

theorem strip_open {J : Set ℝ} (hJ : IsOpen J) : IsOpen (strip i J) :=
  ((DiskChart.chart i).open_target.preimage continuous_subtype_val).inter
    (hJ.preimage ((continuous_fst.comp continuous_subtype_val).sub continuous_const))

theorem solid_iff {q : Space} (hq : q ∈ (DiskChart.chart i).source) :
    DiskChart.chart i q ∈ body g ↔ q.2 ∈ closedDisk := by
  change level g (DiskChart.chart i q) ≤ 0 ↔ q.2.1^2 + q.2.2^2 ≤ 1
  rw [DiskChart.level_chart i hq]
  have pos := mul_pos (sq_pos_of_pos hq.1.2.2) hq.2
  constructor
  · intro h; by_contra! hn; exact (not_lt_of_ge h) (mul_pos pos (sub_pos.mpr hn))
  · intro h; exact mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr h)

private theorem source {J : Set ℝ} (hJ : J ⊆ interval i) (p : J × closedDisk) :
    (p.1.val,p.2.val) ∈ (DiskChart.chart i).source :=
  source_full i _ (hJ p.1.property) p.2

/-- These homeomorphisms include the boundary circles of the disk fibers. -/
def product (J : Set ℝ) (hJ : J ⊆ interval i) : (J × closedDisk) ≃ₜ strip i J where
  toFun p := ⟨⟨DiskChart.chart i (p.1.val,p.2.val),(solid_iff i (source i hJ p)).2 p.2.property⟩,
    (DiskChart.chart i).map_source (source i hJ p),by
      change center i + p.1.val - center i ∈ J
      simpa using p.1.property⟩
  invFun p := ⟨⟨p.val.val.1-center i,p.property.2⟩,⟨((DiskChart.chart i).symm p.val.val).2,by
    apply (solid_iff i ((DiskChart.chart i).map_target p.property.1)).mp
    rw [(DiskChart.chart i).right_inv p.property.1]
    exact p.val.property⟩⟩
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change center i + p.1.val - center i = p.1.val
      abel
    · exact Subtype.ext (congrArg Prod.snd ((DiskChart.chart i).left_inv (source i hJ p)))
  right_inv p := Subtype.ext (Subtype.ext ((DiskChart.chart i).right_inv p.property.1))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (DiskChart.chart i).toOpenPartialHomeomorph.continuousOn.comp_continuous (by fun_prop) (source i hJ)
  continuous_invFun := by
    apply Continuous.prodMk
    · fun_prop
    · apply Continuous.subtype_mk
      exact continuous_snd.comp ((DiskChart.chart i).toOpenPartialHomeomorph.continuousOn_invFun.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) (fun p => p.property.1))

def side := strip i (interval i)

theorem disk_mem (w : closedDisk) :
    (⟨VerticalDisk.diskMap i w,VerticalDisk.in_body i w⟩ : body g) ∈ side i := by
  have h := (DiskChart.chart i).map_source (DiskChart.includes_disk i w)
  change DiskChart.forward i (0,w.val) ∈ (DiskChart.chart i).target at h
  rw [DiskChart.at_zero] at h
  exact ⟨h,by
    change center i - center i ∈ Ioo _ _
    simpa using And.intro (neg_lt_zero.mpr (width_pos i)) (width_pos i)⟩

/-- The central slice of the product is precisely the prescribed geometric disk. -/
theorem mem_disk_iff {p : body g} (hp : p ∈ side i) :
    p.val ∈ range (VerticalDisk.diskMap i) ↔ p.val.1 = center i := by
  constructor
  · rintro ⟨w,hw⟩
    exact hw ▸ rfl
  · intro h
    let w := (product i (interval i) Subset.rfl).symm ⟨p,hp⟩
    have hw : w.1.val = 0 := sub_eq_zero.mpr h
    refine ⟨w.2,?_⟩
    have he := congrArg (fun a : strip i (interval i) => a.val.val)
      ((product i (interval i) Subset.rfl).apply_symm_apply ⟨p,hp⟩)
    change DiskChart.forward i (w.1.val,w.2.val) = p.val at he
    rwa [hw,DiskChart.at_zero] at he

theorem side_disjoint : Pairwise (fun i j : Fin g => Disjoint (side i) (side j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro p hi hj
  have hi' : -(width i) < p.val.1-center i ∧ p.val.1-center i < width i := hi.2
  have hj' : -(width j) < p.val.1-center j ∧ p.val.1-center j < width j := hj.2
  rcases lt_or_gt_of_ne hij with h|h
  · linarith [Cycles.gap h,width_le i,width_le j]
  · linarith [Cycles.gap h,width_le i,width_le j]

end EmbeddedSurfaces.Geometry.Seed.DiskBicollar
