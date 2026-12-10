import EmbeddedSurfaces.Geometry.RimSuccessorExit
import EmbeddedSurfaces.Geometry.RimCommonCore

/-! A successor tube chosen with one homotopy of the entire boundary
circle family. Restriction to angle one gives its section track, and
restriction to a base point gives its meridian comparison. -/
noncomputable section
open Set Function Filter Topology ContinuousMap Manifold OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 600000
namespace EmbeddedSurfaces.Geometry.Rim.NormalUpdate.Coherent
open FramedTube RimIncidence Cutoff RoofStep
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
  (D : ProductTube F.parametrization) (T : FramedTube s) (h : Aligned c s D)
local notation "S" => F.surface.carrier
local notation "E" => OpenComplement (c.replaceMap k)
local notation "Disk" => Metric.closedBall (0:ℂ) 1

private theorem band_at {x : S} (hx : x∈c.annulus.source) :
    x∈band c s ↔ |(c.annulus x).2|≤s.d := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    have e : c.annulus (c.annulus.symm w)=w := c.annulus.right_inv (c.annulus_target _)
    rw [e]; exact abs_le.mpr hw.2
  · intro e
    exact ⟨_,⟨mem_univ _,abs_le.mp e⟩,c.annulus.left_inv hx⟩

private theorem closed_band : IsClosed (band c s) :=
  ((isCompact_univ.prod isCompact_Icc).image (continuousOn_univ.mp
    (c.annulus_onto ▸ c.annulus.contMDiffOn_invFun.continuousOn))).isClosed

include h in
private theorem miss_block {x : S} {z : ℂ} (hx : x∉band c s) : D.chart (x,z)∉c.closedBlock s.radius := by
  rintro ⟨w,hw,e⟩
  have small : ‖w.2‖ ≤ s.radius := by simpa [Metric.mem_closedBall] using hw.2
  have h₁ : |w.2.1| ≤ s.d := (by simp [Prod.norm_def] : |w.2.1| ≤ ‖w.2‖).trans (small.trans s.hr.le)
  have h₂ : ‖w.2.2‖ < s.d := (le_max_right ‖w.2.1‖ ‖w.2.2‖).trans_lt (small.trans_lt s.hr)
  have hz : ‖s.d⁻¹ • w.2.2‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.hd),← div_eq_inv_mul]
    exact (div_lt_one s.hd).mpr h₂
  have eqn := h w.1 w.2.1 (s.d⁻¹ • w.2.2) (h₁.trans (le_add_of_nonneg_right zero_le_one)) hz.le
  rw [smul_smul,mul_inv_cancel₀ s.hd.ne',one_smul] at eqn
  have coordinates := D.chart.injOn (D.full ▸ mem_univ _) (D.full ▸ mem_univ _) (eqn.trans e)
  exact hx ⟨_,⟨mem_univ _,abs_le.mp h₁⟩,congrArg Prod.fst coordinates⟩

include h in
private theorem avoid {x : S} {z : ℂ} (ne : z ≠ 0) (small : ‖z‖≤1) :
    germ c s D T (x,z)∉range (c.replaceMap k) := by
  classical
  by_cases b : x∈band c s
  · simp only [germ,dite_eq_left b,c.replace_mem_range_iff]
    exact T.avoids_arc _ ne (small.trans_lt (by norm_num))
  · simp only [germ,dite_eq_right b]
    rw [c.ranges_agree_outside _ _ s.large s.bounded (miss_block c s D h b)]
    rintro ⟨y,he⟩
    exact ne (congrArg Prod.snd (D.chart.injOn (D.full ▸ mem_univ _) (D.full ▸ mem_univ _) ((D.zero y).trans he))).symm

private def diskMap : C(S × Disk,X.carrier) := by
  let J : C(S × Disk,S × ℂ) := ContinuousMap.fst.prodMk ((⟨Subtype.val,continuous_subtype_val⟩ : C(Disk,ℂ)).comp .snd)
  let Q := (((c.annulus.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl ℂ)).trans
    (Homeomorph.prodAssoc Circle ℝ ℂ).toOpenPartialHomeomorph).trans
    ((OpenPartialHomeomorph.refl Circle).prod T.tube.toOpenPartialHomeomorph)).trans c.block.toOpenPartialHomeomorph
  let region := c.annulus.source ∩ (fun x => c.annulus x) ⁻¹' {w : Annulus | |w.2| < s.d+1}
  have op : IsOpen region := c.annulus.toOpenPartialHomeomorph.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)
  refine ⟨fun w => germ c s D T (w.1,w.2.val),continuous_iff_continuousAt.mpr ?_⟩
  intro w
  by_cases b : w.1∈band c s
  · have wa : w.1∈c.annulus.source := by
      obtain ⟨u,_,e⟩ := b
      exact e ▸ c.annulus.map_target (c.annulus_target u)
    have wr : w.1∈region := ⟨wa,((band_at c s wa).mp b).trans_lt (lt_add_one _)⟩
    have mem : J w ∈ Q.source := by
      refine ⟨⟨⟨⟨wa,mem_univ _⟩,mem_univ _⟩,mem_univ _,?_⟩,c.block_source _⟩
      change ((c.annulus w.1).2,w.2.val) ∈ T.tube.source
      rw [T.domain]
      exact ⟨mem_univ _,(Metric.mem_closedBall.mp w.2.property).trans_lt (by norm_num : (1:ℝ)<2)⟩
    apply ((Q.continuousOn.continuousAt (Q.open_source.mem_nhds mem)).comp J.continuous.continuousAt).congr_of_eventuallyEq
    filter_upwards [(op.preimage (continuous_fst (Y:=Disk))).mem_nhds wr] with v hv
    classical
    by_cases vb : v.1∈band c s
    · simp [germ,vb]; rfl
    · have small : ‖v.2.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using v.2.property
      have far : s.d ≤ |(c.annulus v.1).2| := le_of_not_ge (fun a => vb ((band_at c s hv.1).mpr a))
      simp only [germ,dite_eq_right vb]
      change D.chart (v.1,v.2.val) = c.block ((c.annulus v.1).1,T.tube ((c.annulus v.1).2,v.2.val))
      rw [T.ends _ far _ (small.trans_lt (by norm_num))]
      exact (congrArg (fun x : S => D.chart (x,v.2.val)) (c.annulus.left_inv hv.1)).symm.trans (h _ _ _ hv.2.le small)
  · apply (D.continuous_chart.comp J.continuous).continuousAt.congr_of_eventuallyEq
    filter_upwards [((closed_band c s).isOpen_compl.preimage (continuous_fst (Y:=Disk))).mem_nhds b] with v hv
    simp [germ,show v.1∉band c s from hv]; rfl

private def unitDisk (Y : Type) [TopologicalSpace Y] : C(Y × Circle,Y × Disk) :=
  ⟨fun p => (p.1,⟨(p.2:ℂ),by simp⟩),
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩

/-- The uncompressed geometric parallel, in every angular direction at once. -/
def boundary (c : Coordinates F) {k : LongArc} (s : Cutoff k) (D : ProductTube F.parametrization)
    (T : FramedTube s) (h : Aligned c s D) : C(S × Circle,OpenComplement (c.replaceMap k)) where
  toFun p := ⟨germ c s D T (p.1,(p.2:ℂ)),avoid c s D T h (Circle.coe_ne_zero p.2) (Circle.norm_coe p.2).le⟩
  continuous_toFun := (((diskMap c s D T h).continuous.comp (unitDisk S).continuous).subtype_mk _)

theorem section_at_one : (boundary c s D T h).comp ((ContinuousMap.id S).prodMk (.const _ (1:Circle))) = sectionMap c s D T h := rfl

theorem at_exit (θ z : Circle) :
    boundary c s D T h (exitPoint c s θ,z) = slice c θ (endCircle s z) := by
  apply Subtype.ext
  change germ c s D T (c.annulus.symm (θ,s.d),(z:ℂ)) = c.block (θ,s.d,s.d • (z:ℂ))
  have b : c.annulus.symm (θ,s.d)∈band c s :=
    ⟨_,⟨mem_univ _,by constructor <;> linarith [s.hd]⟩,rfl⟩
  have inv : c.annulus (c.annulus.symm (θ,s.d))=(θ,s.d) := c.annulus.right_inv (c.annulus_target _)
  simp only [germ,dite_eq_left b,inv]
  rw [T.ends s.d (by rw [abs_of_pos s.hd]) _ (by simp)]

private def blend (a b : ℝ) (t : unitInterval) := (1-t.val)*a+t.val*b

private theorem blend_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) (t : unitInterval) : 0<blend a b t := by
  by_cases e : t.val=1
  · simp [blend,e,hb]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne t.property.2 e)) ha)
      (mul_nonneg t.property.1 hb.le)

private def circleAt (K : ProductTube (c.replaceMap k)) (a : ℝ) (ha : 0<a) :
    C(S × Circle,E) := ⟨fun p => VerticalMeridian.inTube K p.1 a ha p.2,by
  apply Continuous.subtype_mk
  exact K.continuous_chart.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).const_smul a))⟩

private def tubeEnlarge (K : ProductTube (c.replaceMap k)) (a : ℝ) (ha : 0<a) :
    (circleAt c K a ha).Homotopy K.boundary where
  toFun p := VerticalMeridian.inTube K p.2.1 (blend a 1 p.1) (blend_pos ha one_pos _) p.2.2
  continuous_toFun := by apply Continuous.subtype_mk; apply K.continuous_chart.comp; dsimp [blend]; fun_prop
  map_zero_left p := by apply Subtype.ext; simp [VerticalMeridian.inTube,blend,circleAt]
  map_one_left p := by apply Subtype.ext; simp [VerticalMeridian.inTube,blend]; rfl

private def diskShrink (K : ProductTube (c.replaceMap k)) (a b : ℝ) (ha : 0<a) (hb : 0<b) (small : b<1)
    (matchR : ∀ x (z : Circle), K.chart (x,a • (z:ℂ))=germ c s D T (x,b • (z:ℂ))) :
    (boundary c s D T h).Homotopy (circleAt c K a ha) := by
  let J : C(unitInterval × (S × Circle), S × Disk) := {
    toFun p := (p.2.1,⟨blend 1 b p.1 • (p.2.2:ℂ),by
      simp only [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (blend_pos one_pos hb _),Circle.norm_coe,mul_one]
      dsimp [blend]; nlinarith [mul_nonneg p.1.property.1 (sub_nonneg.mpr small.le)]⟩)
    continuous_toFun := by apply Continuous.prodMk (by fun_prop); apply Continuous.subtype_mk; dsimp [blend]; fun_prop }
  refine {
    toFun := fun p => ⟨diskMap c s D T h (J p),avoid c s D T h (x:=p.2.1) (z:=(J p).2.val)
      (smul_ne_zero (blend_pos one_pos hb p.1).ne' (Circle.coe_ne_zero p.2.2)) (by simpa only [Metric.mem_closedBall,dist_zero_right] using (J p).2.property)⟩
    continuous_toFun := ((diskMap c s D T h).continuous.comp J.continuous).subtype_mk _
    map_zero_left := fun p => ?_
    map_one_left := fun p => ?_ }
  · apply Subtype.ext; change germ c s D T (p.1,blend 1 b 0 • (p.2:ℂ))=germ c s D T _
    simp [blend]
  · apply Subtype.ext; change germ c s D T (p.1,blend 1 b 1 • (p.2:ℂ))=K.chart _
    simpa [blend] using (matchR p.1 p.2).symm

private theorem radial (K : ProductTube (c.replaceMap k)) (r : ℝ) (hr : 0<r)
    (eqn : ∀ x z, K.chart (x,z)=germ c s D T (x,OpenPartialHomeomorph.univBall (0:ℂ) r z)) :
    (boundary c s D T h).Homotopic K.boundary := by
  obtain ⟨a,b,ha,hb,small,comp⟩ := VerticalMeridian.compression hr (show (0:ℝ)<1 by norm_num)
  exact ⟨(diskShrink c s D T h K a b ha hb small (fun x z => (eqn x _).trans (by rw [comp]))).trans
    (tubeEnlarge c K a ha)⟩

/-- The topological tube constructed directly from the same germ has
the full angular homotopy without smoothness of the incoming tube. -/
theorem topological : (boundary c s D T h).Homotopic (productTube c s D T h).boundary :=
  radial c s D T h _ _ (ProductTube.localRadius_pos _ _ _ _ _) (ProductTube.ofLocal_apply _ _ _ _ _)

/-- One smooth genuine successor with a homotopy of the entire angular
family in the complement. The section and fiber point tracks agree by construction. -/
theorem smooth (fw : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart)
    (bw : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target) :
    ∃ K : ProductTube (c.replaceMap k), ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ K.chart ∧
      ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ K.chart.symm K.chart.target ∧
      (boundary c s D T h).Homotopic K.boundary := by
  obtain ⟨r,K,hr,e,forward,backward⟩ := ProductTube.smooth_of_germ_radial (𝓡 2) (𝓡 4) _ _
    (c.replace_injective k) (zero c s D T h) (smooth_replacement_germ c s D T h fw bw)
  exact ⟨K,forward,backward,radial c s D T h K r hr e⟩

private theorem same_constant {Y : Type} [TopologicalSpace Y] {x : Y} (f g : C(Circle,Y))
    (p : Path x (f 1)) (b : Path x (g 1)) (paths : ∀ t,p t=b t) (eqn : f=g) :
    rebase p (meridian f 1) = rebase b (meridian g 1) := by
  subst g
  exact congrArg (fun t => rebase t (meridian f 1)) (Path.ext (funext paths))

private theorem move_fiber {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {f g : C(Y × Circle,Z)} (H : f.Homotopy g) (x : Y) :
    rebase (H.evalAt (x,1)) (Boundary.meridian g x) = Boundary.meridian f x := by
  let L := H.comp (ContinuousMap.Homotopy.refl (Boundary.fiber x))
  let w := (winding (1:Circle)).symm (.ofAdd 1)
  have e := Based.homotopy L (1:Circle) (.mk (L.evalAt 1)) w
  simp only [Path.Homotopic.Quotient.trans_symm,Based.based_refl] at e
  exact e.symm

def unitTrack (B : ProductTube (c.replaceMap k)) (H : (boundary c s D T h).Homotopy B.boundary) :
    (sectionMap c s D T h).Homotopy (B.unitSection (.const _ 1)) :=
  H.comp (ContinuousMap.Homotopy.refl ((ContinuousMap.id S).prodMk (.const _ (1:Circle))))

/-- For this choice of the entire boundary homotopy the physical signed
output is exactly the structural leaf meridian, at every accessible lead. -/
theorem marked (B : ProductTube (c.replaceMap k)) (H : (boundary c s D T h).Homotopy B.boundary)
    {q : S} (θ : Circle) (a : Path q (entry c s θ)) (hq : q∈access c s) (ha : ∀t,a t∈access c s) :
    pushoutMark c s D h θ a (rebase ((switchPath c s D T h hq).trans ((unitTrack c s D T h B H).evalAt q))
        (Boundary.meridian B.boundary q)) = Amalgam.right (oldEdge c s)
          (RimSurgery.knotEdge (meridian s.normalCircle 1)) (meridian s.normalCircle 1,1) := by
  apply (successor_iff_exit_of c s D T h θ a hq ha B (unitTrack c s D T h B H)).mpr
  let x := exitPoint c s θ
  refine (old_follow _ (H.evalAt (x,1)) (Boundary.meridian B.boundary x)).symm.trans ?_
  change rebase _ (rebase (H.evalAt (x,1)) (Boundary.meridian B.boundary x))=_
  rw [move_fiber]
  unfold exitMeridian
  let j := (slice (k:=k) c θ).comp (endCircle s)
  have comp : onLoops (slice c θ) _ (meridian (endCircle s) 1) = meridian j 1 := (onLoops_comp ..).symm
  rw [comp]
  exact same_constant ((boundary c s D T h).comp (Boundary.fiber x)) j _ _ (fun _ => rfl) (ContinuousMap.ext (at_exit c s D T h θ))

/-- The whole surface-group homomorphism in the common pushout agrees
with the one in the established HNN insertion theorem. -/
theorem marked_section (B : ProductTube (c.replaceMap k)) (H : (boundary c s D T h).Homotopy B.boundary)
    {q : S} (θ : Circle) (a : Path q (entry c s θ)) (hq : q∈access c s) (w : Loops S q) :
    pushoutMark c s D h θ a (rebase ((switchPath c s D T h hq).trans ((unitTrack c s D T h B H).evalAt q))
      (onLoops (B.unitSection (.const _ 1)) q w)) =
      normalMark c s D T h θ a hq (onLoops ((nextTube c s D T h).unitSection (.const _ 1)) q w) := by
  let J := unitTrack c s D T h B H
  let b := switchPath c s D T h hq
  have e := Based.homotopy J q ((.mk b : Arrow _ _) ▷ .mk (J.evalAt q)) w
  simp only [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.trans_refl] at e
  apply congrArg (pushoutMark c s D h θ a)
  refine Eq.trans ?_ (next_basing c s D T h hq w).symm
  rw [e]
  apply toPathClass_injective
  simp only [rebase,toPathClass_mapBasedLoops]
  rfl

local notation "L" => oldEdge c s
local notation "R" => RimSurgery.knotEdge (meridian s.normalCircle 1)
local notation "SM" => (𝓡 2).prod 𝓘(ℝ,ℂ)

/-- Simultaneous signed leaf and old meridian identifications and equality
on every surface loop, for one smooth successor and every accessible lead. -/
theorem realized (fw : ContMDiff SM (𝓡 4) ∞ D.chart) (bw : ContMDiffOn (𝓡 4) SM ∞ D.chart.symm D.chart.target) :
    ∃ (B : ProductTube (c.replaceMap k)), ContMDiff SM (𝓡 4) ∞ B.chart ∧
      ContMDiffOn (𝓡 4) SM ∞ B.chart.symm B.chart.target ∧
      ∃ H : (boundary c s D T h).Homotopy B.boundary, ∀ {q : S} (θ : Circle)
        (a : Path q (entry c s θ)) (hq : q∈access c s) (_ : ∀t,a t∈access c s),
        let e := (rebase ((switchPath c s D T h hq).trans ((unitTrack c s D T h B H).evalAt q))).trans (pushoutMark c s D h θ a)
        e (Boundary.meridian B.boundary q) = Amalgam.left L R (oldMeridian c s) ∧
        e (Boundary.meridian B.boundary q) = Amalgam.right L R (meridian s.normalCircle 1,1) ∧
        ∀ w : Loops S q, e (onLoops (B.unitSection (.const _ 1)) q w) =
          normalMark c s D T h θ a hq (onLoops ((nextTube c s D T h).unitSection (.const _ 1)) q w) := by
  obtain ⟨B,f,b,⟨H⟩⟩ := smooth c s D T h fw bw
  refine ⟨B,f,b,H,fun {q} θ a hq ha => ?_⟩
  have leaf := marked c s D T h B H θ a hq ha
  have edge : Amalgam.left L R (oldMeridian c s)=Amalgam.right L R (meridian s.normalCircle 1,1) := by
    refine (Amalgam.edge_identification L R ((.ofAdd 1),1)).trans ?_
    apply congrArg (Amalgam.right L R)
    change ((meridian s.normalCircle 1)^(1:ℤ),1)=_
    rw [zpow_one]
  exact ⟨leaf.trans edge.symm,leaf,marked_section c s D T h B H θ a hq⟩

open Amalgam Seed.BasedDiskGroup
local notation "J" => annulusSource c
local notation "emb" => AnnularCutTraversal.embedding c
variable (conn : IsPathConnected (range (AnnularCut.core (annulusSource c)))ᶜ)
    (essential : Injective (onLoops (AnnularCut.core (annulusSource c)) 1))
local notation "wide" => AnnularCut.thick_connected J emb s.d s.hd.le conn
local notation "q₀" => (AnnularCutTraversal.diagram c s wide).basepoint
local notation "oldS" => D.unitSection (ContinuousMap.const _ 1)
local notation "m₀" => left L R (oldMeridian c s)

/-- One smooth choice and one based marking identify both signed meridians,
the positive HNN boundary and the actual longitude insertion. -/
theorem hnn (fw : ContMDiff SM (𝓡 4) ∞ D.chart) (bw : ContMDiffOn (𝓡 4) SM ∞ D.chart.symm D.chart.target) :
    ∃ (B : ProductTube (c.replaceMap k)), ContMDiff SM (𝓡 4) ∞ B.chart ∧
      ContMDiffOn (𝓡 4) SM ∞ B.chart.symm B.chart.target ∧
      ∃ (H : (boundary c s D T h).Homotopy B.boundary) (lead : Path q₀ (entry c s 1)) (hq : q₀∈access c s),
        let e := (rebase ((switchPath c s D T h hq).trans ((unitTrack c s D T h B H).evalAt q₀))).trans (pushoutMark c s D h 1 lead)
        (∀t,lead t∈range J) ∧ (∀t,lead t∈access c s) ∧
        e (Boundary.meridian B.boundary q₀) = m₀ ∧
        e (Boundary.meridian B.boundary q₀) = right L R (meridian s.normalCircle 1,1) ∧
        sourceSlope c s («q»:=q₀) 1 lead=AnnularCut.positiveCore J emb s.d s.hd.le wide essential ∧
        (oldMark c s D h 1 lead).symm (onLoops oldS q₀ (AnnularCut.positiveCore J emb s.d s.hd.le wide essential))=oldSlope c s ∧
        AnnularInsertion J emb s.d s.hd.le wide essential
          ((left L R).comp ((oldMark c s D h 1 lead).symm.toMonoidHom.comp (onLoops oldS q₀)))
          (e.toMonoidHom.comp (onLoops (B.unitSection (.const _ 1)) q₀))
          (right L R (toCenter s (T.constantLongitude 1),1))⁻¹ := by
  obtain ⟨B,f,b,H,marked⟩ := realized c s D T h fw bw
  obtain ⟨lead,hq,inside,accessible,sourceEdge,sl,ins⟩ := section_hnn_positive_access c s D T h conn essential
  obtain ⟨old,knot,pointwise⟩ := marked 1 lead hq accessible
  refine ⟨B,f,b,H,lead,hq,inside,accessible,old,knot,sourceEdge,sl,?_⟩
  let e := (rebase ((switchPath c s D T h hq).trans ((unitTrack c s D T h B H).evalAt q₀))).trans (pushoutMark c s D h 1 lead)
  have eqn : e.toMonoidHom.comp (onLoops (B.unitSection (.const _ 1)) q₀) =
      (normalMark c s D T h 1 lead hq).toMonoidHom.comp
        (onLoops ((nextTube c s D T h).unitSection (.const _ 1)) q₀) := MonoidHom.ext pointwise
  exact eqn.symm ▸ ins

end EmbeddedSurfaces.Geometry.Rim.NormalUpdate.Coherent
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.Coherent.smooth
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.Coherent.marked
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.Coherent.realized
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.Coherent.topological
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.Coherent.marked_section
#print axioms EmbeddedSurfaces.Geometry.Rim.NormalUpdate.Coherent.hnn
