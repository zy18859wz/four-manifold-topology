import EmbeddedSurfaces.Geometry.RimOrientedCapCore

/-! The embedded boundary torus in the actual affine knot complement, together
with a simultaneous homotopy of both peripheral coordinates to the cutoff. -/
noncomputable section
open Set Function Filter Topology ContinuousMap
open scoped OnePoint
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.OrientedCap
variable {k : LongArc} {s : Cutoff k} (T : FramedTube s)

abbrev Width (s : Cutoff k) := Set.Ici s.d

private def straightFiber (r : Width s) (z w : Circle) : Slice :=
  (r.val * (z:ℂ).re, s.d • (w:ℂ))

private theorem sf_nonzero (r : Width s) (z w : Circle) : straightFiber r z w≠0 := by
  exact fun h => smul_ne_zero s.hd.ne' w.coe_ne_zero (congrArg Prod.snd h)

private theorem sf_norm (r : Width s) (z w : Circle) :
    ‖straightFiber r z w‖=max (r.val * |(z:ℂ).re|) s.d := by
  simp [straightFiber,Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_mul,
    abs_of_pos (s.hd.trans_le r.property), abs_of_pos s.hd]

private theorem sf_bound (r : Width s) (z w : Circle) : ‖straightFiber r z w‖≤r.val := by
  rw [sf_norm]
  exact max_le (mul_le_of_le_one_right (s.hd.trans_le r.property).le (by simpa using Complex.abs_re_le_norm (z:ℂ))) r.property

private theorem sf_radial (r : Width s) (z w : Circle) :
    radial r.val (straightFiber r z w) ∉ range k.arc := by
  let x := straightFiber r z w
  have hr := s.hd.trans_le r.property
  have nz := norm_pos_iff.mpr (sf_nonzero r z w)
  have hnorm : r.val≤‖radial r.val x‖ := by
    rw [norm_radial,le_div_iff₀ nz,sq]
    exact mul_le_mul_of_nonneg_left (sf_bound r z w) hr.le
  apply (k.off_axis_iff s.large s.bounded ((s.hr.trans_le r.property).trans_le hnorm)).mpr
  change (r.val^2/‖x‖^2) • (s.d • (w:ℂ)) ≠ 0
  exact smul_ne_zero (div_ne_zero (pow_ne_zero _ hr.ne') (pow_ne_zero _ nz.ne'))
    (smul_ne_zero s.hd.ne' w.coe_ne_zero)

private def lowerPoint (v : Width s × (Circle × Circle)) : Cutoff.SliceExterior k :=
  ⟨T.tube (v.1.val*(v.2.1:ℂ).re,(v.2.2:ℂ)), T.avoids_arc _ v.2.2.coe_ne_zero (by simp)⟩

private def upperPoint (v : Width s × (Circle × Circle)) : Cutoff.SliceExterior k :=
  ⟨radial v.1.val (straightFiber v.1 v.2.1 v.2.2),sf_radial _ _ _⟩

private theorem agree (v : Width s × (Circle × Circle)) (h : (v.2.1:ℂ).im=0) :
    lowerPoint T v = upperPoint v := by
  have hr := s.hd.trans_le v.1.property
  have hre : |(v.2.1:ℂ).re|=1 := by simpa using Complex.abs_re_eq_norm.mpr h
  have hw : |v.1.val*(v.2.1:ℂ).re|=v.1.val := by rw [abs_mul,abs_of_pos hr,hre,mul_one]
  have n : ‖straightFiber v.1 v.2.1 v.2.2‖=v.1.val := by rw [sf_norm,hre,mul_one,max_eq_left v.1.property]
  apply Subtype.ext
  change T.tube _ = radial _ _
  have endRight : s.d ≤ |v.1.val*(v.2.1:ℂ).re| := hw.symm ▸ v.1.property
  rw [T.ends _ endRight _ (by simp),radial,n,div_self (pow_ne_zero _ hr.ne'),one_smul]
  rfl

def boundaryFamily : C(Width s × (Circle × Circle),Cutoff.SliceExterior k) where
  toFun v := if (v.2.1:ℂ).im≤0 then lowerPoint T v else upperPoint v
  continuous_toFun := by
    apply continuous_if_le (by fun_prop) continuous_const _ _ (agree T)
    · apply Continuous.continuousOn
      apply Continuous.subtype_mk
      apply T.tube.contMDiffOn_toFun.continuousOn.comp_continuous
      · fun_prop
      · intro v
        rw [T.domain]
        exact ⟨mem_univ _,by simp⟩
    · apply Continuous.continuousOn
      apply Continuous.subtype_mk
      change Continuous (fun v : Width s × (Circle × Circle) => (v.1.val^2/‖straightFiber v.1 v.2.1 v.2.2‖^2) • straightFiber v.1 v.2.1 v.2.2)
      have hc : Continuous (fun v : Width s × (Circle × Circle) => straightFiber v.1 v.2.1 v.2.2) := by
        unfold straightFiber; fun_prop
      exact ((by fun_prop : Continuous (fun v : Width s × (Circle × Circle) => v.1.val^2)).div
        (hc.norm.pow _) (fun v => pow_ne_zero _ (norm_ne_zero_iff.mpr (sf_nonzero _ _ _)))).smul hc

def boundary (r : Width s) : C(Circle × Circle,Cutoff.SliceExterior k) :=
  (boundaryFamily T).comp ((ContinuousMap.const _ r).prodMk (.id _))

theorem boundary_lower (r : Width s) (z w : Circle) (h : (z:ℂ).im≤0) :
    (boundary T r (z,w)).val=T.tube (r.val*(z:ℂ).re,(w:ℂ)) := congrArg Subtype.val (if_pos h : (boundaryFamily T) (r,z,w) = _)

theorem boundary_upper (r : Width s) (z w : Circle) (h : 0≤(z:ℂ).im) :
    (boundary T r (z,w)).val=radial r.val (r.val*(z:ℂ).re,s.d • (w:ℂ)) := by
  by_cases le : (z:ℂ).im≤0
  · exact congrArg Subtype.val ((if_pos le : (boundaryFamily T) (r,z,w) = _).trans (agree T _ (le_antisymm le h)))
  · exact congrArg Subtype.val (if_neg le : (boundaryFamily T) (r,z,w) = _)

def cutoffWidth : Width s := ⟨s.d,show s.d ≤ s.d from le_rfl⟩

/-- At the original cutoff the closing half already lies on the standard
return parallel with constant positive normal radius. -/
theorem cutoff_upper (z w : Circle) (h : 0≤(z:ℂ).im) :
    (boundary T cutoffWidth (z,w)).val=(s.d*(z:ℂ).re,s.d • (w:ℂ)) := by
  rw [boundary_upper T _ _ _ h]
  have n : ‖straightFiber (cutoffWidth (s:=s)) z w‖=s.d :=
    le_antisymm (sf_bound (cutoffWidth (s:=s)) z w) (by rw [sf_norm]; exact le_max_right _ _)
  change radial s.d (straightFiber cutoffWidth z w)=_
  rw [radial,n,div_self (pow_ne_zero _ s.hd.ne'),one_smul]
  rfl

/-- Both coordinates vary in the same homotopy; its track at (1,w)
runs along the straight right-hand end from the cutoff to the large box. -/
def expand (r : Width s) : (boundary T cutoffWidth).Homotopy (boundary T r) where
  toFun p := boundary T ⟨s.d+p.1.val*(r.val-s.d),le_add_of_nonneg_right (mul_nonneg p.1.property.1 (sub_nonneg.mpr r.property))⟩ p.2
  continuous_toFun := by
    apply (boundaryFamily T).continuous.comp
    apply Continuous.prodMk _ continuous_snd
    apply Continuous.subtype_mk
    fun_prop
  map_zero_left _ := by simp [boundary,cutoffWidth]
  map_one_left _ := by simp [boundary]

def fiberDisk (z : Circle) : Disk := ⟨(z:ℂ),by simp⟩

theorem attach (b : Box T) (z w : Circle) :
    (↑(boundary T ⟨b.R,b.large.le⟩ (z,w)).val : OnePoint Slice) = assemble b (z,fiberDisk w) := by
  by_cases h : (z:ℂ).im≤0
  · rw [boundary_lower T _ _ _ h,on_lower b _ _ h]; rfl
  · rw [boundary_upper T _ _ _ (le_of_not_ge h),on_upper b _ _ (le_of_not_ge h),pole]
    exact (if_neg (sf_nonzero (⟨b.R,b.large.le⟩ : Width s) z w)).symm

theorem embedded_boundary (b : Box T) : IsEmbedding (boundary T ⟨b.R,b.large.le⟩) := by
  apply (boundary T _).continuous.isClosedEmbedding _ |>.isEmbedding
  rintro ⟨z,w⟩ ⟨z',w'⟩ he
  have e := congrArg (fun p : Cutoff.SliceExterior k => (↑p.val : OnePoint Slice)) he
  change (↑(boundary T _ (z,w)).val : OnePoint Slice)=↑(boundary T _ (z',w')).val at e
  rw [attach,attach] at e
  have g := (embedding b).injective e
  exact Prod.ext (congrArg (fun p : Circle × Disk => p.1) g) (Subtype.ext (congrArg (fun p : Circle × Disk => p.2.val) g))

end EmbeddedSurfaces.Geometry.Rim.OrientedCap
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.expand
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.embedded_boundary
