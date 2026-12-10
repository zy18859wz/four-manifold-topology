import EmbeddedSurfaces.Geometry.SeedRound

/-! The g vertical meridian disks. In the plane x = cᵢ, use the positive
segment from the top of the i-th hole to the outer circle. The square root
factor in the transverse coordinate is strictly positive even at its ends. -/
noncomputable section
open Set Function Topology Manifold
open scoped BigOperators ContDiff
namespace EmbeddedSurfaces.Geometry.Seed

def closedDisk : Set Plane := {w | w.1^2+w.2^2 ≤ 1}
def boundaryCircle : Set Plane := {w | w.1^2+w.2^2 = 1}

private theorem diskCompact : IsCompact closedDisk := by
  have hclosed : IsClosed closedDisk := isClosed_le (by change Continuous (fun w : Plane => w.1^2+w.2^2); fun_prop) continuous_const
  apply IsCompact.of_isClosed_subset ((isCompact_Icc (α := ℝ) (a := -1) (b := 1)).prod (isCompact_Icc (a := -1) (b := 1))) hclosed
  rintro ⟨u,v⟩ h; change u^2+v^2 ≤ 1 at h
  exact ⟨abs_le.mp (by rw [← abs_one,← sq_le_sq]; nlinarith [sq_nonneg v]),
    abs_le.mp (by rw [← abs_one,← sq_le_sq]; nlinarith [sq_nonneg u])⟩

instance diskCompactSpace : CompactSpace closedDisk := isCompact_iff_compactSpace.mp diskCompact

namespace VerticalDisk
variable {g : ℕ} (i : Fin g)

def top := Real.sqrt ((radius g)^2 - (center i)^2)
def width := (top i-1)/2
def ordinate (u : ℝ) := 1+(1+u)*width i
def factor (u : ℝ) := (top i+ordinate i u)*(ordinate i u+1)*
  ∏ j ∈ Finset.univ.erase i, hole j (center i,ordinate i u)

theorem top_sq : (top i)^2 = (radius g)^2-(center i)^2 := by
  apply Real.sq_sqrt
  have hm := center_margin i
  nlinarith [mul_nonneg (show 0 ≤ radius g-center i by linarith)
    (show 0 ≤ radius g+center i by linarith [radius_pos g,center_pos i])]

theorem top_gt_one : 1 < top i := by
  have ht := top_sq i
  have hm := center_margin i
  have hr := radius_pos g
  have hc := center_pos i
  have hpos : 0 ≤ top i := Real.sqrt_nonneg _
  by_contra! hp
  have hsq := sq_le_sq' (a := top i) (b := 1) (by linarith) hp
  nlinarith [mul_nonneg (show 0 ≤ radius g-center i-3 by linarith) (show 0 ≤ radius g+center i+3 by linarith),
    sq_nonneg (top i-1)]

theorem width_pos : 0 < width i := by unfold width; linarith [top_gt_one i]

private theorem hole_at_center {j : Fin g} (hij : j ≠ i) (y : ℝ) : 0 < hole j (center i,y) := by
  have hh := hole_separation hij.symm (p := (center i,0)) (by simp [hole])
  unfold hole at hh ⊢
  dsimp only at *
  nlinarith [sq_nonneg y]

theorem factor_pos (u : ℝ) (hu : -1 ≤ u) : 0 < factor i u := by
  have h : 1 ≤ ordinate i u := by unfold ordinate; nlinarith [mul_nonneg (show 0 ≤ 1+u by linarith) (width_pos i).le]
  unfold factor
  exact mul_pos (mul_pos (by linarith [top_gt_one i]) (by linarith))
    (Finset.prod_pos fun j hj => hole_at_center i (Finset.ne_of_mem_erase hj) _)

/-- Profile along the entire vertical line, with the two tip factors pulled
out; it holds even outside the disk. -/
theorem profile_ordinate (u : ℝ) : profile g (center i,ordinate i u) =
    (width i)^2*(1-u^2)*factor i u := by
  rw [profile,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  unfold factor hole outer
  dsimp only
  have ht := top_sq i
  have houter : (radius g)^2-(center i)^2-(ordinate i u)^2 =
      (top i-ordinate i u)*(top i+ordinate i u) := by rw [← ht]; ring
  rw [houter]
  unfold ordinate width
  ring

/-- Smooth on a neighborhood of the ordinary parameter disk. -/
def parametrization (w : Plane) : Space :=
  (center i, ordinate i w.1,width i * Real.sqrt (factor i w.1) * w.2)

theorem parameter_bound {w : Plane} (hw : w ∈ closedDisk) : -1 ≤ w.1 := by
  change w.1^2+w.2^2 ≤ 1 at hw
  nlinarith [sq_nonneg (w.1+1),sq_nonneg w.2]

theorem parametrization_smooth {w : Plane} (hw : w ∈ closedDisk) :
    ContDiffAt ℝ ∞ (parametrization i) w := by
  have hpos := factor_pos i _ (parameter_bound hw)
  have hfac : ContDiff ℝ ∞ (fun p : Plane => factor i p.1) := by unfold factor hole ordinate; fun_prop
  have hs := hfac.contDiffAt.sqrt hpos.ne'
  unfold parametrization ordinate; fun_prop

theorem level_formula (w : Plane) (hw : -1 ≤ w.1) : level g (parametrization i w) =
    (width i)^2*factor i w.1*(w.1^2+w.2^2-1) := by
  change (width i * Real.sqrt (factor i w.1) * w.2)^2 - profile g (center i,ordinate i w.1) = _
  rw [profile_ordinate]
  simp only [mul_pow,Real.sq_sqrt (factor_pos i _ hw).le]
  ring

def diskMap (w : closedDisk) := parametrization i w.val

theorem disk_embedding : IsClosedEmbedding (diskMap i) := by
  have hcont : Continuous (diskMap i) := continuousOn_iff_continuous_restrict.mp
    (fun w hw => (parametrization_smooth i hw).continuousAt.continuousWithinAt)
  apply hcont.isClosedEmbedding
  intro w v he
  have h₁ := congrArg (fun p : Space => p.2.1) he
  have h₂ := congrArg (fun p : Space => p.2.2) he
  change 1+(1+w.val.1)*width i = 1+(1+v.val.1)*width i at h₁
  have h : w.val.1 = v.val.1 := by
    have hc := mul_right_cancel₀ (width_pos i).ne' (add_left_cancel h₁)
    linarith
  apply Subtype.ext
  refine Prod.ext h ?_
  change width i * Real.sqrt (factor i w.val.1)*w.val.2 = width i * Real.sqrt (factor i v.val.1)*v.val.2 at h₂
  rw [← h] at h₂
  exact mul_left_cancel₀ (mul_pos (width_pos i) (Real.sqrt_pos_of_pos (factor_pos i _ (parameter_bound w.property)))).ne' h₂

theorem in_body (w : closedDisk) : diskMap i w ∈ body g := by
  change level g (parametrization i w.val) ≤ 0
  rw [level_formula _ _ (parameter_bound w.property)]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (factor_pos i _ (parameter_bound w.property)).le)
    (sub_nonpos.mpr w.property)

theorem meets_surface_iff (w : closedDisk) :
    diskMap i w ∈ surface g ↔ w.val ∈ boundaryCircle := by
  change level g (parametrization i w.val) = 0 ↔ w.val.1^2+w.val.2^2=1
  rw [level_formula _ _ (parameter_bound w.property),mul_eq_zero]
  have h := (mul_pos (sq_pos_of_pos (width_pos i)) (factor_pos i _ (parameter_bound w.property))).ne'
  simp [h,sub_eq_zero]

theorem disjoint_disks {j : Fin g} (hij : i ≠ j) : Disjoint (range (diskMap i)) (range (diskMap j)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨w,rfl⟩ ⟨v,h⟩
  have hc : center j = center i := congrArg Prod.fst h
  unfold center at hc
  apply hij
  apply Fin.ext
  have hr : (j.val : ℝ) = i.val := by linarith
  exact_mod_cast hr.symm

/-- Explicit smooth local left inverse to the whole disk parametrization. -/
def inverseParameter (q : Space) : Plane :=
  let u := (q.2.1-1)/width i-1
  (u,q.2.2/(width i*Real.sqrt (factor i u)))

private theorem recover_u (u : ℝ) : (ordinate i u-1)/width i-1 = u := by
  unfold ordinate
  field_simp [(width_pos i).ne']; ring

theorem inverse_on_strip (w : Plane) (hh : 0 < factor i w.1) :
    inverseParameter i (parametrization i w) = w := by
  unfold inverseParameter parametrization
  dsimp only
  rw [recover_u]
  have hm := mul_pos (width_pos i) (Real.sqrt_pos_of_pos hh)
  refine Prod.ext rfl ?_
  change width i * √(factor i w.1) * w.2 / (width i * √(factor i w.1)) = _
  field_simp [(width_pos i).ne']

theorem differential_injective (w : closedDisk) :
    Injective (fderiv ℝ (parametrization i) w.val) := by
  let f := parametrization i
  let r := inverseParameter i
  let u := fun q : Space => (q.2.1-1)/width i-1
  have hu : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have hfac : ContDiff ℝ ∞ (factor i) := by unfold factor ordinate hole; fun_prop
  have hpos := factor_pos i _ (parameter_bound w.property)
  have hU : u (f w.val) = w.val.1 := recover_u _ _
  have hpos' : 0 < factor i (u (f w.val)) := by rwa [hU]
  have hs := (hfac.comp hu).contDiffAt.sqrt hpos'.ne'
  have hd : DifferentiableAt ℝ r (f w.val) := by
    change DifferentiableAt ℝ (fun q : Space => (u q,q.2.2/(width i*√(factor i (u q))))) _
    have H := hs.differentiableAt (by simp)
    have hh := (mul_pos (width_pos i) (Real.sqrt_pos_of_pos hpos')).ne'
    fun_prop (disch := assumption)
  have hf := (parametrization_smooth i w.property).differentiableAt (by simp)
  have he : r ∘ f =ᶠ[𝓝 w.val] id := by
    have hc : Continuous (fun q : Plane => factor i q.1) := hfac.continuous.comp continuous_fst
    have H : {v : Plane | 0 < factor i v.1} ∈ 𝓝 w.val := (isOpen_lt continuous_const hc).mem_nhds hpos
    filter_upwards [H] with q hq
    exact inverse_on_strip i q hq
  have hL := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hd hf, fderiv_id] at hL
  intro x y hxy
  have hh := congrArg (fderiv ℝ r (f w.val)) hxy
  change (fderiv ℝ r (f w.val) ∘L fderiv ℝ f w.val) x = (fderiv ℝ r (f w.val) ∘L fderiv ℝ f w.val) y at hh
  rwa [hL] at hh

/-- These disks exhaust the indicated half-plane slices of the solid. -/
theorem range_eq_slice : range (diskMap i) = body g ∩ {q : Space | q.1 = center i ∧ 1 ≤ q.2.1} := by
  ext q
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨in_body i w,rfl,?_⟩
    change 1 ≤ 1+(1+w.val.1)*width i
    exact le_add_of_nonneg_right (mul_nonneg (by linarith [parameter_bound w.property]) (width_pos i).le)
  · rintro ⟨hb,hx,hy⟩
    let w := inverseParameter i q
    have hu : -1 ≤ w.1 := by
      change -1 ≤ (q.2.1-1)/width i-1
      linarith [div_nonneg (sub_nonneg.mpr hy) (width_pos i).le]
    have hpos := factor_pos i _ hu
    have H : parametrization i w = q := by
      apply Prod.ext hx.symm
      apply Prod.ext
      · change 1+(1+((q.2.1-1)/width i-1))*width i = q.2.1
        field_simp [(width_pos i).ne']; ring
      · change width i*√(factor i w.1)*(q.2.2/(width i*√(factor i w.1))) = q.2.2
        have hh := (mul_pos (width_pos i) (Real.sqrt_pos_of_pos hpos)).ne'
        field_simp [(width_pos i).ne']
    refine ⟨⟨w,?_⟩,H⟩
    have hL := level_formula i w hu
    rw [H] at hL
    change level g q ≤ 0 at hb
    change w.1^2+w.2^2 ≤ 1
    have hB : w.1^2+w.2^2-1 ≤ 0 := nonpos_of_mul_nonpos_right
      (hL ▸ hb) (mul_pos (sq_pos_of_pos (width_pos i)) hpos)
    linarith

end VerticalDisk
end EmbeddedSurfaces.Geometry.Seed
