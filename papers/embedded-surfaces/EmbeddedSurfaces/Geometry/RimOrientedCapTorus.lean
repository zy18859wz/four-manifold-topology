import EmbeddedSurfaces.Geometry.RimOrientedCap

/-! A compact tubular solid torus formed by the given framed long arc and
a closed return through the stereographic pole. -/
noncomputable section
open Set Function Filter Topology ContinuousMap
open scoped OnePoint
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.OrientedCap
variable {k : LongArc} {s : Cutoff k} (T : FramedTube s)

abbrev Disk := Metric.closedBall (0:ℂ) 1

private theorem disk_bound (w : Disk) : ‖w.val‖ ≤ 1 := by simpa only [dist_zero_right] using Metric.mem_closedBall.mp w.property
private theorem domain (t : ℝ) (w : Disk) : (t,w.val) ∈ T.tube.source := by
  rw [T.domain]
  exact ⟨mem_univ _,by simpa using (disk_bound w).trans_lt (by norm_num : (1:ℝ)<2)⟩

/-- Both end disks lie outside the entire possibly knotted compact part
of the tube. Such cutting radii always exist. -/
structure Box where
  R : ℝ
  large : s.d < R
  encloses : ∀ (t : ℝ) (w : Disk), |t|≤s.d → ‖T.tube (t,w.val)‖ < R

theorem exists_box : Nonempty (Box T) := by
  let S := Icc (-s.d) s.d ×ˢ Metric.closedBall (0:ℂ) 1
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hs : S ⊆ T.tube.source := by
    intro p hp
    exact domain T p.1 ⟨p.2,hp.2⟩
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (T.tube.contMDiffOn_toFun.continuousOn.mono hs)
  refine ⟨⟨max s.d C+1,by linarith [le_max_left s.d C],?_⟩⟩
  intro t w ht
  have bound := hC (t,w.val) ⟨abs_le.mp ht,w.property⟩
  linarith [le_max_right s.d C]

variable {T} (b : Box T)

theorem Box.positive : 0<b.R := s.hd.trans b.large

def axial (z : Circle) := b.R*(z:ℂ).re

private theorem abs_axial_le (z : Circle) : |axial b z| ≤ b.R := by
  rw [axial,abs_mul,abs_of_pos b.positive]
  exact mul_le_of_le_one_right b.positive.le (by simpa using Complex.abs_re_le_norm (z:ℂ))

private theorem abs_axial_lt (z : Circle) (hz : (z:ℂ).im≠0) : |axial b z| < b.R := by
  rw [axial,abs_mul,abs_of_pos b.positive]
  exact mul_lt_of_lt_one_right b.positive (by simpa using Complex.abs_re_lt_norm.mpr hz)

private theorem seam (z : Circle) (hz : (z:ℂ).im=0) : |axial b z| = b.R := by
  have h : |(z:ℂ).re| = 1 := by simpa using Complex.abs_re_eq_norm.mpr hz
  simp [axial,abs_mul,abs_of_pos b.positive,h]

private def standard (p : Circle × Disk) : Slice := (axial b p.1, s.d • p.2.val)
private def inner (p : Circle × Disk) : Slice := T.tube (axial b p.1,p.2.val)

private theorem norm_normal (w : Disk) : ‖s.d • w.val‖ < b.R := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos s.hd]
  exact (mul_le_of_le_one_right s.hd.le (disk_bound w)).trans_lt b.large

private theorem st_bound (p : Circle × Disk) : ‖standard b p‖ ≤ b.R :=
  max_le (by simpa only [standard,Real.norm_eq_abs] using abs_axial_le b p.1) (norm_normal b p.2).le

private theorem st_strict (p : Circle × Disk) (h : (p.1:ℂ).im≠0) : ‖standard b p‖ < b.R :=
  max_lt (by simpa only [standard,Real.norm_eq_abs] using abs_axial_lt b p.1 h) (norm_normal b p.2)

private theorem inner_eq (p : Circle × Disk) (h : s.d≤|axial b p.1|) : inner b p=standard b p :=
  T.ends _ h _ ((disk_bound p.2).trans_lt (by norm_num))

private theorem inner_bound (p : Circle × Disk) : ‖inner b p‖ ≤ b.R := by
  rcases le_total s.d |axial b p.1| with h | h
  · rw [inner_eq b p h]; exact st_bound b p
  · exact (b.encloses _ _ h).le

/-- The lower semicircle follows the parameter of the knotted arc in
increasing order. The upper semicircle closes it through infinity. -/
def assemble (p : Circle × Disk) : OnePoint Slice :=
  if (p.1:ℂ).im ≤ 0 then ↑(inner b p) else pole b.R (standard b p)

private theorem sew (p : Circle × Disk) (h : (p.1:ℂ).im=0) :
    (↑(inner b p) : OnePoint Slice) = pole b.R (standard b p) := by
  have eqn := seam b p.1 h
  rw [inner_eq b p (eqn ▸ b.large.le)]
  apply (pole_fixed b.positive _).symm
  change max ‖axial b p.1‖ ‖s.d • p.2.val‖ = b.R
  rw [Real.norm_eq_abs,eqn,max_eq_left (norm_normal b p.2).le]

theorem continuous_assemble : Continuous (assemble b) := by
  have hi : Continuous (inner b) := by
    apply T.tube.contMDiffOn_toFun.continuousOn.comp_continuous
    · dsimp [axial]; fun_prop
    · intro p; exact domain T _ _
  have hs : Continuous (standard b) := by unfold standard axial; fun_prop
  exact continuous_if_le (by fun_prop) continuous_const
    (OnePoint.continuous_coe.comp hi).continuousOn
    ((continuous_pole b.positive).comp hs).continuousOn (sew b)

private theorem circle_eq {x y : Circle} (hre : (x:ℂ).re=(y:ℂ).re)
    (sign : ((x:ℂ).im≤0 ∧ (y:ℂ).im≤0) ∨ (0≤(x:ℂ).im ∧ 0≤(y:ℂ).im)) : x=y := by
  apply Subtype.ext
  apply Complex.ext hre
  have sqr : (x:ℂ).im ^ 2 = (y:ℂ).im ^ 2 := by
    rw [←Complex.sq_norm_sub_sq_re,←Complex.sq_norm_sub_sq_re,hre]
    simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqr with h|h
  · exact h
  rcases sign with h'|h' <;> linarith [h'.1,h'.2]

private theorem re_eq {x y : Circle} (h : axial b x=axial b y) : (x:ℂ).re=(y:ℂ).re :=
  mul_left_cancel₀ b.positive.ne' h

private theorem inner_inj (x y : Circle × Disk) (hx : (x.1:ℂ).im≤0) (hy : (y.1:ℂ).im≤0)
    (h : inner b x=inner b y) : x=y := by
  have e := T.tube.toPartialEquiv.injOn (domain T (axial b x.1) x.2) (domain T (axial b y.1) y.2) h
  exact Prod.ext (circle_eq (re_eq b (congrArg Prod.fst e)) (.inl ⟨hx,hy⟩)) (Subtype.ext (congrArg Prod.snd e))

private theorem cap_inj (x y : Circle × Disk) (hx : 0≤(x.1:ℂ).im) (hy : 0≤(y.1:ℂ).im)
    (h : pole b.R (standard b x)=pole b.R (standard b y)) : x=y := by
  have e := pole_injective b.positive h
  have n : s.d • x.2.val=s.d • y.2.val := congrArg Prod.snd e
  exact Prod.ext (circle_eq (re_eq b (congrArg Prod.fst e)) (.inr ⟨hx,hy⟩))
    (Subtype.ext ((smul_right_injective _ s.hd.ne') n))

private theorem cap_outer (p : Circle × Disk) (h : 0<(p.1:ℂ).im) {x : Slice} (hx : ‖x‖≤b.R) :
    pole b.R (standard b p) ≠ ↑x := by
  by_cases hz : standard b p=0
  · simp [pole,hz]
  rw [pole,if_neg hz,ne_eq,OnePoint.coe_eq_coe]
  intro he
  have n := norm_radial b.R (standard b p)
  rw [he] at n
  have strict := st_strict b p h.ne'
  have pos := norm_pos_iff.mpr hz
  have bound : b.R < b.R ^ 2 / ‖standard b p‖ := by
    rw [lt_div_iff₀ pos, sq]
    exact mul_lt_mul_of_pos_left strict b.positive
  linarith

theorem embedding : IsEmbedding (assemble b) := by
  apply (continuous_assemble b).isClosedEmbedding _ |>.isEmbedding
  intro x y h
  by_cases hx : (x.1:ℂ).im≤0 <;> by_cases hy : (y.1:ℂ).im≤0 <;> simp only [assemble,hx,hy,ite_true,ite_false] at h
  · exact inner_inj b x y hx hy (OnePoint.coe_injective h)
  · exact False.elim (cap_outer b y (lt_of_not_ge hy) (inner_bound b x) h.symm)
  · exact False.elim (cap_outer b x (lt_of_not_ge hx) (inner_bound b y) h)
  · exact cap_inj b x y (le_of_not_ge hx) (le_of_not_ge hy) h

theorem on_lower (z : Circle) (w : Disk) (hz : (z:ℂ).im≤0) :
    assemble b (z,w)=↑(T.tube (axial b z,w.val)) := if_pos hz

theorem on_upper (z : Circle) (w : Disk) (hz : 0≤(z:ℂ).im) :
    assemble b (z,w)=pole b.R (axial b z,s.d • w.val) := by
  by_cases h : (z:ℂ).im≤0
  · exact (on_lower b z w h).trans (sew b (z,w) (le_antisymm h hz))
  · exact if_neg h

end EmbeddedSurfaces.Geometry.Rim.OrientedCap
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.exists_box
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.embedding
