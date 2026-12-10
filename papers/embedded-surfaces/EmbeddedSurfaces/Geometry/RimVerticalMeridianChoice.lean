import EmbeddedSurfaces.Geometry.RimSmoothNextTube
import EmbeddedSurfaces.Geometry.RimMeridian

/-! The smooth replacement tube can be chosen with its actual oriented normal
fiber freely homotopic to the positive knot meridian. A straight end of the
long arc fixes the sign; a section alone would not fix it. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap
open scoped Manifold ContDiff
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.VerticalMeridian
open NormalUpdate Cutoff
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F)
    {k : LongArc} (s : Cutoff k) (D : ProductTube F.parametrization) (T : FramedTube s)

private def interp (a b : ℝ) (t : unitInterval) := (1-t.val)*a+t.val*b

private theorem interp_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) (t : unitInterval) :
    0 < interp a b t := by
  by_cases e : t.val=1
  · simp [interp,e,hb]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne t.property.2 e)) ha)
      (mul_nonneg t.property.1 hb.le)

private def atTail (r : ℝ) (hr : 0<r) (z : Circle) : SliceExterior k :=
  ⟨(s.d,r • (z:ℂ)),(k.off_axis_iff s.large s.bounded (s.hr.trans_le ((le_abs_self _).trans
    (le_max_left |s.d| ‖r • (z:ℂ)‖)))).mpr (smul_ne_zero hr.ne' (Circle.coe_ne_zero z))⟩

private def tailCircleAt (r : ℝ) (hr : 0<r) : C(Circle,SliceExterior k) :=
  ⟨atTail s r hr,by apply Continuous.subtype_mk; fun_prop⟩

private def tailScale (r : ℝ) (hr : 0<r) : s.tailCircle.Homotopy (tailCircleAt s r hr) where
  toFun p := atTail s (interp 1 r p.1) (interp_pos one_pos hr _) p.2
  continuous_toFun := by apply Continuous.subtype_mk; dsimp [interp]; fun_prop
  map_zero_left z := by apply Subtype.ext; change (s.d,interp 1 r 0 • (z:ℂ))=(s.d,(1:ℝ) • (z:ℂ)); simp [interp]
  map_one_left z := by apply Subtype.ext; simp [atTail,interp,tailCircleAt]

def inTube {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y] {f : S → Y}
    (K : ProductTube f) (x : S) (r : ℝ) (hr : 0<r) (z : Circle) : OpenComplement f :=
  ⟨K.chart (x,r • (z:ℂ)),by
    rintro ⟨y,e⟩
    rw [←K.zero y] at e
    exact (smul_ne_zero hr.ne' (Circle.coe_ne_zero z)) (congrArg Prod.snd ((K.chart.isOpenEmbedding K.full).injective e)).symm⟩

def smallCircle {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y] {f : S → Y}
    (K : ProductTube f) (x : S) (r : ℝ) (hr : 0<r) : C(Circle,OpenComplement f) :=
  ⟨fun z => inTube K x r hr z,by
    apply Continuous.subtype_mk
    apply K.continuous_chart.comp
    exact continuous_const.prodMk (continuous_subtype_val.const_smul r)⟩

def tubeScale {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y] {f : S → Y}
    (K : ProductTube f) (x : S) (r : ℝ) (hr : 0<r) :
    (smallCircle K x r hr).Homotopy (K.boundary.comp (Boundary.fiber x)) where
  toFun p := inTube K x (interp r 1 p.1) (interp_pos hr one_pos _) p.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply K.continuous_chart.comp
    apply continuous_const.prodMk
    dsimp [interp]; fun_prop
  map_zero_left z := by apply Subtype.ext; simp [inTube,interp,smallCircle]
  map_one_left z := by apply Subtype.ext; simp [inTube,interp]; rfl

/-- Uniform compression of a circle at a sufficiently small input radius
is a positive dilation of the original circle of radius less than any prescribed positive bound. -/
theorem compression {r ε : ℝ} (hr : 0<r) (hε : 0<ε) : ∃ (a b : ℝ), 0<a ∧ 0<b ∧ b<ε ∧
    ∀ z : Circle, OpenPartialHomeomorph.univBall (0:ℂ) r (a • (z:ℂ))=b • (z:ℂ) := by
  let a := ε / (1+r)
  have ha : 0<a := by dsimp [a]; positivity
  let d := Real.sqrt (1+a^2)
  have hd : 1≤d := by dsimp [d]; exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg a])
  let b := (r*d⁻¹)*a
  have hd0 : 0<d := zero_lt_one.trans_le hd
  have hb : 0<b := by dsimp [b]; positivity
  have hra : r*a<ε := by
    change r*(ε/(1+r))<ε
    rw [← mul_div_assoc,div_lt_iff₀ (by linarith)]; nlinarith
  have hb' : b<ε := by
    have : b≤r*a := by
      dsimp [b]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr.le (inv_le_one_of_one_le₀ hd)) ha.le
    linarith
  refine ⟨a,b,ha,hb,hb',fun z => ?_⟩
  rw [OpenPartialHomeomorph.univBall,dite_eq_left hr]
  change r • ((Real.sqrt (1+‖a • (z:ℂ)‖^2))⁻¹ • (a • (z:ℂ))) + 0 = _
  simp only [add_zero,norm_smul,Real.norm_eq_abs,abs_of_pos ha,Circle.norm_coe,mul_one,smul_smul]
  exact congrArg (fun t : ℝ => t • (z:ℂ)) (mul_assoc ..).symm

/-- The reference fiber is located at the straight positive end of the
replaced annulus. The comparison lives in the actual new complement. -/
def orientedFiber (K : ProductTube (c.replaceMap k)) : Prop :=
  ((includeSlice (k:=k) c).comp s.normalCircle).Homotopic
    (K.boundary.comp (Boundary.fiber (c.annulus.symm (1,s.d))))

private theorem tail (K : ProductTube (c.replaceMap k)) {r : ℝ} (hr : 0<r)
    (rad : ∀ x z, K.chart (x,z)=germ c s D T (x,OpenPartialHomeomorph.univBall (0:ℂ) r z)) :
    orientedFiber c s K := by
  obtain ⟨a,b,ha,hb,small,comp⟩ := compression hr (show (0:ℝ)<2 by norm_num)
  let x := c.annulus.symm (1,s.d)
  have hmem : x ∈ band c s := ⟨(1,s.d),⟨mem_univ _,by constructor <;> linarith [s.hd]⟩,rfl⟩
  have inv : c.annulus x = (1,s.d) := c.annulus.right_inv (c.annulus_target _)
  have eqn : (includeSlice (k:=k) c).comp (tailCircleAt s (s.d*b) (mul_pos s.hd hb)) =
      smallCircle K x a ha := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change c.block (1,s.d,(s.d*b) • (z:ℂ)) = K.chart (x,a • (z:ℂ))
    rw [rad,comp]
    classical
    unfold germ
    rw [dite_eq_left hmem,inv,T.ends s.d (by simp [abs_of_pos s.hd]) _ (by simpa [norm_smul,abs_of_pos hb] using small),smul_smul]
  have H := (s.toTail.trans (tailScale s (s.d*b) (mul_pos s.hd hb)))
  have h : ((includeSlice (k:=k) c).comp s.normalCircle).Homotopic
      ((includeSlice (k:=k) c).comp (tailCircleAt s (s.d*b) (mul_pos s.hd hb))) :=
    (Homotopic.refl _).comp ⟨H⟩
  exact (eqn ▸ h).trans ⟨tubeScale K x a ha⟩

variable (h : Aligned c s D)
/-- The topological replacement chart uses the same radial compression,
so its rotation also retains the oriented fiber. -/
theorem reframe_productTube_oriented (u : C(F.surface.carrier,Circle)) :
    orientedFiber c s ((productTube c s D T h).reframe u) := by
  let K := productTube c s D T h
  have base : orientedFiber c s K := tail c s D T K
    (ProductTube.localRadius_pos _ (germ c s D T) (c.replace_injective k) (zero c s D T h) (local_germ c s D T h))
    (ProductTube.ofLocal_apply _ _ _ _ _)
  exact base.trans ⟨K.reframe_fiber_homotopy u _ (PathConnectedSpace.somePath _ _)⟩

local notation "SM" => (𝓡 2).prod 𝓘(ℝ,ℂ)
include h in
/-- Simultaneously retain the oriented fiber, both differential properties,
and the exact crossing section homotopy in the new complement. -/
theorem smooth_next_oriented
    (forward : ContMDiff SM (𝓡 4) ∞ D.chart)
    (backward : ContMDiffOn (𝓡 4) SM ∞ D.chart.symm D.chart.target) :
    ∃ K : ProductTube (c.replaceMap k), ContMDiff SM (𝓡 4) ∞ K.chart ∧
      ContMDiffOn (𝓡 4) SM ∞ K.chart.symm K.chart.target ∧ orientedFiber c s K ∧
      Nonempty ((sectionMap c s D T h).Homotopy (K.unitSection (ContinuousMap.const _ 1))) := by
  obtain ⟨r,K,hr,rad,fw,bw⟩ := ProductTube.smooth_of_germ_radial (𝓡 2) (𝓡 4) _ _
    (c.replace_injective k) (zero c s D T h) (smooth_replacement_germ c s D T h forward backward)
  obtain ⟨v,⟨H⟩⟩ := normal_in c s D T h K
  obtain ⟨u,sm,⟨phase⟩⟩ := SmoothNormalGauge.representative (n:=2) v
  refine ⟨K.reframe u,K.reframe_smooth fw sm,K.reframe_inverse_smooth u bw sm,?_,?_⟩
  · exact (tail c s D T K hr rad).trans ⟨K.reframe_fiber_homotopy u _ (PathConnectedSpace.somePath _ _)⟩
  · rw [K.reframe_section]
    exact ⟨H.trans (K.gaugeTrack phase)⟩

end EmbeddedSurfaces.Geometry.Rim.VerticalMeridian
#print axioms EmbeddedSurfaces.Geometry.Rim.VerticalMeridian.smooth_next_oriented

#print axioms EmbeddedSurfaces.Geometry.Rim.VerticalMeridian.reframe_productTube_oriented
