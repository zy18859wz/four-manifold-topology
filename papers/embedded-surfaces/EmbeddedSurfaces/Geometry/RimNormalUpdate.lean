import EmbeddedSurfaces.Geometry.NormalCollarSection
import EmbeddedSurfaces.Geometry.LocalProductTube
import EmbeddedSurfaces.Geometry.RimOrdered
import EmbeddedSurfaces.Geometry.RimFraming

/-! One surgery on a surface with a product normal tube in coordinates
aligned with the framing on a finite closed band. The new surface's tube
and its crossing parallel are constructed in the actual complement. -/
noncomputable section
open Set Function Filter Topology ContinuousMap Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate
open OAI.AlgebraicTopology.VanKampen RimIncidence
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
  (D : ProductTube F.parametrization) (T : FramedTube s)
local notation "S" => F.surface.carrier
local notation "B" => c.block
local notation "A" => c.annulus

/-- Compatibility is specified on a bounded old tubular coordinate block.
It makes no reference to any post-surgery map or homomorphism. -/
def Aligned : Prop := ∀ θ (u : ℝ) (z : ℂ), |u| ≤ s.d+1 → ‖z‖ ≤ 1 →
    D.chart (c.annulus.symm (θ,u),z) = B (θ,u,s.d • z)

def band : Set S := c.annulus.symm '' (univ ×ˢ Icc (-s.d) s.d)
private theorem closedBand : IsClosed (band c s) :=
  ((isCompact_univ.prod isCompact_Icc).image (continuousOn_univ.mp
    (c.annulus_onto ▸ c.annulus.contMDiffOn_invFun.continuousOn))).isClosed
private theorem band_mem (x : S) (hx : x ∈ c.annulus.source) : x ∈ band c s ↔ |(A x).2| ≤ s.d := by
  constructor
  · rintro ⟨w,hw,e⟩; subst x
    exact (congrArg (fun b : Annulus => |b.2|) (c.annulus.right_inv (c.annulus_target w))).le.trans (abs_le.mpr hw.2)
  · intro h; exact ⟨A x,⟨mem_univ _,abs_le.mp h⟩,c.annulus.left_inv hx⟩
private theorem band_in {x : S} (h : x ∈ band c s) : x ∈ c.annulus.source := by
  obtain ⟨w,_,rfl⟩ := h
  exact c.annulus.map_target (c.annulus_target w)

private def region : Set S := c.annulus.source ∩ A ⁻¹' {w : Annulus | |w.2| < s.d+1}
private theorem openRegion : IsOpen (region c s) :=
  c.annulus.toOpenPartialHomeomorph.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)
private theorem band_region {x : S} (h : x ∈ band c s) : x ∈ region c s :=
  ⟨band_in c s h,((band_mem c s x (band_in c s h)).mp h).trans_lt (lt_add_one _)⟩

private def localTube : OpenPartialHomeomorph (S × ℂ) X.carrier :=
  (((c.annulus.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl ℂ)).trans
    (Homeomorph.prodAssoc Circle ℝ ℂ).toOpenPartialHomeomorph).trans
    ((OpenPartialHomeomorph.refl Circle).prod T.tube.toOpenPartialHomeomorph)).trans c.block.toOpenPartialHomeomorph

def germ (p : S × ℂ) : X.carrier := by
  classical
  exact if _ : p.1 ∈ band c s then B ((A p.1).1,T.tube ((A p.1).2,p.2)) else D.chart p

private theorem inRegion (aligned : Aligned c s D) {x : S} (hr : x ∈ region c s)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : germ c s D T (x,z) = B ((A x).1,T.tube ((A x).2,z)) := by
  classical
  unfold germ
  split_ifs with h
  · rfl
  · have far : s.d ≤ |(A x).2| := le_of_not_ge (fun le => h ((band_mem c s x hr.1).mpr le))
    rw [T.ends _ far _ (hz.trans_lt (by norm_num))]
    have e := aligned (A x).1 (A x).2 z hr.2.le hz
    exact (congrArg (fun y : S => D.chart (y,z)) (c.annulus.left_inv hr.1)).symm.trans e

theorem zero (aligned : Aligned c s D) (x : S) : germ c s D T (x,0) = c.replaceMap k x := by
  classical
  by_cases h : x ∈ band c s
  · rw [inRegion c s D T aligned (band_region c s h) (by simp),T.center,c.replace_on _ (band_in c s h)]; rfl
  · have off : x ∉ c.core := by
      rintro ⟨w,hw,e⟩
      apply h
      exact ⟨w,⟨mem_univ _,⟨(neg_le_neg (s.large.trans s.hr.le)).trans hw.2.1,hw.2.2.trans (s.large.trans s.hr.le)⟩⟩,e⟩
    simp [germ,h,D.zero,c.replace_off_core k off]

theorem local_germ (aligned : Aligned c s D) :
    IsLocalHomeomorphOn (germ c s D T) (univ ×ˢ ({0} : Set ℂ)) := by
  apply IsLocalHomeomorphOn.mk
  rintro ⟨x,z⟩ ⟨_,hz⟩
  obtain rfl : z=0 := hz
  by_cases hx : x ∈ band c s
  · let U := region c s ×ˢ Metric.ball (0:ℂ) 1
    have op : IsOpen U := (openRegion c s).prod Metric.isOpen_ball
    have mem : (x,(0:ℂ)) ∈ U := ⟨band_region c s hx,Metric.mem_ball_self one_pos⟩
    have chartmem : (x,(0:ℂ)) ∈ (localTube c s T).source := by
      refine ⟨⟨⟨⟨band_in c s hx,mem_univ _⟩,mem_univ _⟩,mem_univ _,?_⟩,c.block_source _⟩
      change ((A x).2,(0:ℂ)) ∈ T.tube.source
      rw [T.domain]; exact ⟨mem_univ _,Metric.mem_ball_self (by norm_num)⟩
    refine ⟨(localTube c s T).restr U,⟨chartmem,mem_interior_iff_mem_nhds.mpr (op.mem_nhds mem)⟩,?_⟩
    intro w h
    have hu : w ∈ U := interior_subset h.2
    exact inRegion c s D T aligned hu.1 (by simpa [Metric.mem_ball] using (show dist w.2 0 ≤ 1 from hu.2.le))
  · let U := (band c s)ᶜ ×ˢ (univ : Set ℂ)
    have op : IsOpen U := (closedBand c s).isOpen_compl.prod isOpen_univ
    refine ⟨D.chart.restr U,⟨D.full ▸ mem_univ _,mem_interior_iff_mem_nhds.mpr (op.mem_nhds (show (x,(0:ℂ)) ∈ U from ⟨hx,mem_univ _⟩))⟩,?_⟩
    intro w h
    have hu : w ∈ U := interior_subset h.2
    simp [germ,show w.1 ∉ band c s from hu.1]

def productTube (aligned : Aligned c s D) : ProductTube (c.replaceMap k) :=
  ProductTube.ofLocal _ (germ c s D T) (c.replace_injective k) (zero c s D T aligned) (local_germ c s D T aligned)

private theorem oldBlock {x : S} {z : ℂ} (aligned : Aligned c s D) (hit : D.chart (x,z) ∈ c.closedBlock s.radius) :
    x ∈ band c s ∧ ‖z‖ < 1 := by
  obtain ⟨w,hw,e⟩ := hit
  have small : ‖w.2‖ ≤ s.radius := by simpa [Metric.mem_closedBall] using hw.2
  have h₁ : |w.2.1| < s.d := (by simpa [Prod.norm_def] using (le_max_left ‖w.2.1‖ ‖w.2.2‖ : ‖w.2.1‖ ≤ _ ) : |w.2.1| ≤ ‖w.2‖).trans_lt (small.trans_lt s.hr)
  have h₂ : ‖w.2.2‖ < s.d := (le_max_right ‖w.2.1‖ ‖w.2.2‖).trans_lt (small.trans_lt s.hr)
  have hz : ‖s.d⁻¹ • w.2.2‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.hd),← div_eq_inv_mul]; exact (div_lt_one s.hd).mpr h₂
  have eqn := aligned w.1 w.2.1 (s.d⁻¹ • w.2.2) (h₁.le.trans (le_add_of_nonneg_right zero_le_one)) hz.le
  rw [smul_smul,mul_inv_cancel₀ s.hd.ne',one_smul] at eqn
  have coordinates := D.chart.injOn (D.full ▸ mem_univ _) (D.full ▸ mem_univ _) (eqn.trans e)
  have ex : c.annulus.symm (w.1,w.2.1) = x := congrArg Prod.fst coordinates
  have ez : s.d⁻¹ • w.2.2 = z := congrArg Prod.snd coordinates
  exact ⟨⟨(w.1,w.2.1),⟨mem_univ _,abs_le.mp h₁.le⟩,ex⟩,ez ▸ hz⟩

/-- The *entire* old unit section lies in the common outside. -/
theorem old_outside (aligned : Aligned c s D) (x : S) : D.chart (x,(1:ℂ)) ∉ c.closedBlock s.radius := by
  intro h
  simpa using (oldBlock c s D aligned h).2

private theorem away (aligned : Aligned c s D) (x : S) {r : unitInterval} (hr : 0 < r.val) :
    germ c s D T (x,(r.val:ℂ)) ∉ range (c.replaceMap k) := by
  classical
  by_cases h : x ∈ band c s
  · rw [inRegion c s D T aligned (band_region c s h) (by simpa [abs_of_nonneg hr.le] using r.property.2),
      c.replace_mem_range_iff]
    exact T.avoids_arc _ (Complex.ofReal_ne_zero.mpr hr.ne') (by simpa [abs_of_nonneg hr.le] using r.property.2.trans_lt (by norm_num : (1:ℝ)<2))
  · simp only [germ,dite_eq_right h]
    rw [c.ranges_agree_outside _ _ s.large s.bounded (fun h' => h (oldBlock c s D aligned h').1)]
    exact fun ⟨y,he⟩ => (Complex.ofReal_ne_zero.mpr hr.ne') (congrArg Prod.snd
      (D.chart.injOn (D.full ▸ mem_univ _) (D.full ▸ mem_univ _) ((D.zero y).trans he))).symm

def collar (aligned : Aligned c s D) : C(S × unitInterval,X.carrier) := by
  refine ⟨fun w => germ c s D T (w.1,(w.2.val:ℂ)),continuous_iff_continuousAt.mpr ?_⟩
  intro w
  let J : C(S × unitInterval,S × ℂ) := ⟨fun w => (w.1,(w.2.val:ℂ)),by fun_prop⟩
  by_cases h : w.1 ∈ band c s
  · have hr := (openRegion c s).preimage (continuous_fst (Y:=unitInterval)) |>.mem_nhds (band_region c s h)
    have mem : J w ∈ (localTube c s T).source := by
      refine ⟨⟨⟨⟨band_in c s h,mem_univ _⟩,mem_univ _⟩,mem_univ _,?_⟩,c.block_source _⟩
      change ((A w.1).2,(w.2.val:ℂ)) ∈ T.tube.source
      rw [T.domain]; exact ⟨mem_univ _,by simpa [Metric.mem_ball,abs_of_nonneg w.2.property.1] using w.2.property.2.trans_lt (by norm_num : (1:ℝ)<2)⟩
    apply (((localTube c s T).continuousOn.continuousAt ((localTube c s T).open_source.mem_nhds mem)).comp J.continuous.continuousAt).congr_of_eventuallyEq
    filter_upwards [hr] with v hv
    exact inRegion c s D T aligned hv (by simpa [abs_of_nonneg v.2.property.1] using v.2.property.2)
  · apply (D.continuous_chart.comp J.continuous).continuousAt.congr_of_eventuallyEq
    filter_upwards [((closedBand c s).isOpen_compl.preimage (continuous_fst (Y:=unitInterval))).mem_nhds h] with v hv
    simp [germ,J,show v.1 ∉ band c s from hv]

def sectionMap (aligned : Aligned c s D) : C(S,OpenComplement (c.replaceMap k)) :=
  ProductTube.collarSlice (collar c s D T aligned) (fun x _ hr => away c s D T aligned x hr) 1 one_pos

/-- A graph in the new unit normal-circle bundle represents the constructed
global parallel in the complement, without any post-surgery section data. -/
theorem normal (aligned : Aligned c s D) :
    ∃ u : C(S,Circle), Nonempty ((sectionMap c s D T aligned).Homotopy ((productTube c s D T aligned).unitSection u)) :=
  (productTube c s D T aligned).section_of_collar (collar c s D T aligned)
    (zero c s D T aligned) (fun x _ hr => away c s D T aligned x hr)

/-- The old unit section through the actual common outside, with its
canonical inclusions into the old and new exteriors. -/
def oldOutside (aligned : Aligned c s D) : C(S,c.outside k s.radius) := by
  let v := D.unitSection (ContinuousMap.const _ 1)
  refine ⟨fun x => ⟨⟨(v x).val,?_⟩,old_outside c s D aligned x⟩,?_⟩
  · exact mt (c.ranges_agree_outside k s.radius s.large s.bounded (old_outside c s D aligned x)).mp (v x).property
  · exact ((continuous_subtype_val.comp v.continuous).subtype_mk _).subtype_mk _

def oldInNew (aligned : Aligned c s D) : C(S,OpenComplement (c.replaceMap k)) := (into _).comp (oldOutside c s D aligned)

def access : Set S := {x | x ∈ c.annulus.source → s.d ≤ |(A x).2|}

theorem outside_section (aligned : Aligned c s D) {x : S} (hx : x ∈ access c s) :
    sectionMap c s D T aligned x = oldInNew c s D aligned x := by
  apply Subtype.ext
  change germ c s D T (x,(1:ℂ)) = D.chart (x,1)
  by_cases h : x ∈ band c s
  · let m := A x
    have hi := band_in c s h
    have he := aligned m.1 m.2 1 ((band_region c s h).2.le) (by simp)
    rw [inRegion c s D T aligned (band_region c s h) (by simp),T.ends _ (hx hi) _ (by simp)]
    exact he.symm.trans (congrArg (fun y : S => D.chart (y,(1:ℂ))) (c.annulus.left_inv hi))
  · simp [germ,h]

theorem section_annulus (aligned : Aligned c s D) (θ : Circle) (u : ℝ) (hu : |u| ≤ s.d) :
    (sectionMap c s D T aligned (c.annulus.symm (θ,u))).val = B (θ,T.tube (u,1)) := by
  let x := c.annulus.symm (θ,u)
  have e : A x = (θ,u) := c.annulus.right_inv (c.annulus_target _)
  have mem : x ∈ band c s := ⟨(θ,u),⟨mem_univ _,abs_le.mp hu⟩,rfl⟩
  change germ c s D T (x,(1:ℂ)) = _
  rw [inRegion c s D T aligned (band_region c s mem) (by simp),e]

/-- Local formulas for the germ at any point of the zero section. The knot
formula holds on an open neighborhood of the joining circle as well. -/
theorem germ_coordinate_cases (aligned : Aligned c s D) (x : S) :
    (∃ U : Set (S × ℂ), IsOpen U ∧ (x,0)∈U ∧ EqOn (germ c s D T) D.chart U) ∨
    (x ∈ (A).source ∧ ∃ U : Set (S × ℂ), IsOpen U ∧ (x,0)∈U ∧
      EqOn (germ c s D T) (fun p => B ((A p.1).1,T.tube ((A p.1).2,p.2))) U) := by
  by_cases hx : x ∈ band c s
  · right
    refine ⟨band_in c s hx,region c s ×ˢ Metric.ball (0:ℂ) 1,
      (openRegion c s).prod Metric.isOpen_ball,⟨band_region c s hx,Metric.mem_ball_self one_pos⟩,?_⟩
    intro w hw
    exact inRegion c s D T aligned hw.1 (by simpa [Metric.mem_ball] using (show dist w.2 0 ≤ 1 from hw.2.le))
  · left
    refine ⟨(band c s)ᶜ ×ˢ univ,(closedBand c s).isOpen_compl.prod isOpen_univ,⟨hx,mem_univ _⟩,?_⟩
    intro w hw
    simp [germ,show w.1 ∉ band c s from hw.1]

/-- The actual crossing parallel expressed in any chosen tube on the new
embedding. This keeps the original section homotopy and its point tracks. -/
theorem normal_in (aligned : Aligned c s D) (K : ProductTube (c.replaceMap k)) :
    ∃ u : C(S,Circle), Nonempty ((sectionMap c s D T aligned).Homotopy (K.unitSection u)) :=
  K.section_of_collar (collar c s D T aligned) (zero c s D T aligned)
    (fun x _ hr => away c s D T aligned x hr)

end EmbeddedSurfaces.Geometry.Rim.NormalUpdate
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.germ_coordinate_cases
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.normal_in
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.productTube
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.normal
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.outside_section
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.section_annulus
