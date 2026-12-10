import EmbeddedSurfaces.Geometry.SeedCircleRegions
import EmbeddedSurfaces.Geometry.SeedVerticalAnnuli
import EmbeddedSurfaces.Geometry.SeedHorizontal
import EmbeddedSurfaces.Geometry.SeedVerticalHeight

/-! A full open topological product block about each of the physically
embedded vertical rims. The axial parameter descends from the upper page
towards the lower page; zero is the middle core. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.VerticalTopologicalBlock
open PageCover PageBoundary CircuitIndex BoundaryCircles ProductMarking
attribute [local irreducible] ProductMarking.actual

/-- Smooth scalar reparametrization of the open middle third. The marked
page homeomorphism and normal tube entering the full blocks are topological. -/
def transverse : ℝ ≃ₜ Middle := VerticalHeight.parametrization
def height (u : ℝ) : unitInterval :=
  ⟨(transverse u).val,by constructor <;> linarith [(transverse u).property.1,(transverse u).property.2]⟩

theorem descends : StrictAnti (fun u => (height u).val) := VerticalHeight.descends

theorem center : height 0=OddAccess.half := Subtype.ext VerticalHeight.midpoint

variable {g : ℕ} (hg : 0<g) (i : Color g) (angle : Circle ≃ₜ Clock)
private abbrev E := BoundaryCircles.equivalence g hg
private abbrev D := circleRegions (E hg)
private def chartAnnulus : Rim.Annulus ≃ₜ PageCover.seam g ((D hg).patch i) :=
  (angle.prodCongr transverse).trans (PageCover.annulus (E hg) i).symm

def cylinder : C(Rim.Annulus,surface g) :=
  ((surfaceEquiv g).symm : C(wall g,surface g)).comp
    ((ContinuousMap.subtypeVal (PageCover.seam g ((D hg).patch i))).comp (chartAnnulus hg i angle : C(_, _)))

theorem cylinder_open : IsOpenEmbedding (cylinder hg i angle) :=
  (surfaceEquiv g).symm.isOpenEmbedding.comp
    (((cover (D hg)).openE () i).isOpenEmbedding_subtypeVal.comp (chartAnnulus hg i angle).isOpenEmbedding)

theorem cylinder_value (θ : Circle) (u : ℝ) :
    cylinder hg i angle (θ,u) = VerticalAnnuli.annuli g hg ((i,angle θ),height u) := rfl

theorem core (θ : Circle) :
    cylinder hg i angle (θ,0)=VerticalAnnuli.cores g hg (i,angle θ) := by
  rw [cylinder_value,center]; rfl

theorem south_fiber (θ : Circle) (hz : angle θ=0) (u : ℝ) :
    (cylinder hg 0 angle (θ,u)).val = ((actual g).symm (PageBoundary.south g,height u)).val := by
  rw [cylinder_value,hz]; exact VerticalAnnuli.first_fiber g hg _

theorem exceptional_fiber (r : ℕ) (θ : Circle) (hz : angle θ=((1/2:ℝ):Clock)) (u : ℝ) :
    (cylinder (show 0<2*r+1 by omega) (VerticalAnnuli.second r) angle (θ,u)).val =
      ((actual (2*r+1)).symm ((OddAccess.q₂ r).val,height u)).val := by
  rw [cylinder_value,hz]; exact VerticalAnnuli.second_fiber r _

private theorem time_of (θ : Circle) (u : ℝ) :
    (surfaceEquiv g (cylinder hg i angle (θ,u))).val.2=height u :=
  congrArg (fun x : wall g => x.val.2) ((surfaceEquiv g).apply_symm_apply _)

theorem pages_outside (x : Page g) : Horizontal.upper g x ∉ range (cylinder hg i angle) ∧
    Horizontal.lower g x ∉ range (cylinder hg i angle) := by
  have up : (surfaceEquiv g (Horizontal.upper g x)).val.2=1 :=
    congrArg Prod.snd ((actual g).apply_symm_apply (x,1))
  have low : (surfaceEquiv g (Horizontal.lower g x)).val.2=0 :=
    congrArg Prod.snd ((actual g).apply_symm_apply (x,0))
  constructor
  · rintro ⟨⟨θ,u⟩,e⟩
    have t := (time_of hg i angle θ u).symm.trans ((congrArg (fun v : surface g =>
      (surfaceEquiv g v).val.2) e).trans up)
    have h := congrArg Subtype.val t
    change (transverse u).val=1 at h
    linarith [(transverse u).property.2]
  · rintro ⟨⟨θ,u⟩,e⟩
    have t := (time_of hg i angle θ u).symm.trans ((congrArg (fun v : surface g =>
      (surfaceEquiv g v).val.2) e).trans low)
    have h := congrArg Subtype.val t
    change (transverse u).val=0 at h
    linarith [(transverse u).property.1]

private def line (a b : unitInterval) : Path a b where
  toFun := Icc.convexComb a b
  continuous_toFun := Icc.continuous_convexComb _ _
  source' := Icc.convexComb_zero _ _
  target' := Icc.convexComb_one _ _

def fiber (θ : Circle) : C(unitInterval,surface g) :=
  (VerticalAnnuli.annuli g hg).comp ((ContinuousMap.const _ (i,angle θ)).prodMk (.id _))

private def axialHeight (d : ℝ) : Path (height (-d)) (height d) where
  toFun t := height ((1-t.val)*(-d)+t.val*d)
  continuous_toFun := by
    have H : Continuous height := (continuous_subtype_val.comp transverse.continuous).subtype_mk _
    apply H.comp; fun_prop
  source' := by simp
  target' := by simp

def entryAccess (θ : Circle) (d : ℝ) := (line 1 (height (-d))).map (fiber hg i angle θ).continuous
def traverse (θ : Circle) (d : ℝ) := (axialHeight d).map (fiber hg i angle θ).continuous
def exitAccess (θ : Circle) (d : ℝ) := (line (height d) 0).map (fiber hg i angle θ).continuous

theorem traverse_value (θ : Circle) (d : ℝ) (t : unitInterval) :
    traverse hg i angle θ d t=cylinder hg i angle (θ,(1-t.val)*(-d)+t.val*d) := rfl

private theorem fiber_time (θ : Circle) (s : unitInterval) :
    (surfaceEquiv g (fiber hg i angle θ s)).val.2=s :=
  congrArg Prod.snd ((actual g).apply_symm_apply (_,s))

/-- The two access paths miss the open axial band, including every other angle. -/
theorem avoids (θ z : Circle) (d u : ℝ) (hu : |u|<d) (t : unitInterval) :
    entryAccess hg i angle θ d t ≠ cylinder hg i angle (z,u) ∧
    exitAccess hg i angle θ d t ≠ cylinder hg i angle (z,u) := by
  have lo := descends (abs_lt.mp hu).1
  have hi := descends (abs_lt.mp hu).2
  have hr (a b : unitInterval) (he : fiber hg i angle θ (line a b t)=cylinder hg i angle (z,u)) :
      (Icc.convexComb a b t).val=(height u).val :=
    congrArg Subtype.val ((fiber_time hg i angle θ _).symm.trans ((congrArg (fun x : surface g =>
      (surfaceEquiv g x).val.2) he).trans (time_of hg i angle z u)))
  constructor
  · intro H
    have eqn:=hr 1 (height (-d)) H
    change (1-t.val)*1+t.val*(height (-d)).val=(height u).val at eqn
    nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (height (-d)).property.2)]
  · intro H
    have eqn:=hr (height d) 0 H
    change (1-t.val)*(height d).val+t.val*0=(height u).val at eqn
    nlinarith [mul_nonneg t.property.1 (height d).property.1]

def descendingFiber (θ : Circle) := (line 1 0).map (fiber hg i angle θ).continuous

/-- Splitting the vertical basing at the two cutoff heights gives the positive
axial traversal, up to homotopy relative to its actual endpoints. -/
theorem single_crossing (θ : Circle) (d : ℝ) :
    (descendingFiber hg i angle θ).Homotopic ((entryAccess hg i angle θ d).trans
      ((traverse hg i angle θ d).trans (exitAccess hg i angle θ d))) := by
  let A := line 1 (height (-d))
  let B := axialHeight d
  let C := line (height d) 0
  let : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  have h : (line 1 0).Homotopic (A.trans (B.trans C)) :=
    Path.Homotopic.Quotient.exact (Subsingleton.elim ..)
  simpa only [A,B,C,descendingFiber,entryAccess,exitAccess,traverse,Path.map_trans] using h.map (fiber hg i angle θ)

/-- At the distinguished angle the original downward connector has exactly
this parametrized fiber, including its endpoints. -/
theorem south_connector (θ : Circle) (hz : angle θ=0) (t : unitInterval) :
    descendingFiber hg 0 angle θ t=Horizontal.lambda g t := by
  apply Subtype.ext
  change (VerticalAnnuli.annuli g hg ((0,angle θ),line 1 0 t)).val=_
  rw [hz,VerticalAnnuli.first_fiber]
  have h : line 1 0 t=unitInterval.symm t := by
    apply Subtype.ext; change (1-t.val)*1+t.val*0=1-t.val; ring
  rw [h]; rfl


variable {X : Type} [TopologicalSpace X] {f : surface g → X} (tube : ProductTube f)
    (d : ℝ) (hd : 0<d)

private def scale : ℂ ≃ₜ ℂ where
  toFun z := d⁻¹ • z
  invFun z := d • z
  left_inv _ := by simp [hd.ne']
  right_inv _ := by simp [hd.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def block (x : Rim.Block) : X := tube.chart (cylinder hg i angle (x.1,x.2.1), d⁻¹ • x.2.2)

include hd in
theorem block_open : IsOpenEmbedding (block hg i angle tube d) :=
  (tube.chart.isOpenEmbedding tube.full).comp (((cylinder_open hg i angle).prodMap (scale d hd).isOpenEmbedding).comp
    (Homeomorph.prodAssoc Circle ℝ ℂ).symm.isOpenEmbedding)

include hd in
/-- Incidence of the physical embedded surface with the entire open block. -/
theorem block_meets (x : Rim.Block) : block hg i angle tube d x ∈ range f ↔ x.2.2=0 := by
  constructor
  · rintro ⟨y,h⟩
    have E := (tube.chart.isOpenEmbedding tube.full).injective ((tube.zero y).trans h)
    have H := congrArg Prod.snd E
    change (0:ℂ)=d⁻¹ • x.2.2 at H
    exact (smul_eq_zero.mp H.symm).resolve_left (inv_ne_zero hd.ne')
  · intro z
    exact ⟨_,by unfold block; rw [z,smul_zero,tube.zero]⟩

include hd in
/-- The normal coordinate agrees with the global tube on every point,
with exactly the cutoff dilation used in the smooth alignment formula. -/
theorem aligned (θ : Circle) (u : ℝ) (z : ℂ) :
    block hg i angle tube d (θ,u,d • z) = tube.chart (cylinder hg i angle (θ,u),z) := by
  simp [block,hd.ne']

theorem distinct {j : Color g} (hij : i≠j) (other : Circle ≃ₜ Clock) (e : ℝ) :
    Disjoint (range (block hg i angle tube d)) (range (block hg j other tube e)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  have k := congrArg Prod.fst ((tube.chart.isOpenEmbedding tube.full).injective h)
  change cylinder hg j other (y.1,y.2.1) = cylinder hg i angle (x.1,x.2.1) at k
  rw [cylinder_value,cylinder_value] at k
  exact hij (congrArg (fun z : (Color g × Clock) × unitInterval => z.1.1)
    ((VerticalAnnuli.embedded g hg).injective k)).symm

/-- Intrinsic coordinates on the vertical open subannulus. -/
def intrinsic : OpenPartialHomeomorph (surface g) Rim.Annulus :=
  ((cylinder_open hg i angle).toOpenPartialHomeomorph _).symm

theorem intrinsic_onto : (intrinsic hg i angle).target=univ := rfl

/-- The full-source ambient block as a chart in the topological category. -/
def ambient : OpenPartialHomeomorph Rim.Block X :=
  (block_open hg i angle tube d hd).toOpenPartialHomeomorph _

theorem ambient_full : (ambient hg i angle tube d hd).source=univ := rfl

theorem zero_section (θ : Circle) (u : ℝ) :
    ambient hg i angle tube d hd (θ,u,0)=f ((intrinsic hg i angle).symm (θ,u)) := by
  change tube.chart (cylinder hg i angle (θ,u),d⁻¹ • (0:ℂ))=f (cylinder hg i angle (θ,u))
  rw [smul_zero,tube.zero]

end EmbeddedSurfaces.Geometry.Seed.VerticalTopologicalBlock
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalTopologicalBlock.block_open
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalTopologicalBlock.block_meets
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalTopologicalBlock.aligned
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalTopologicalBlock.pages_outside
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalTopologicalBlock.distinct

#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalTopologicalBlock.avoids
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalTopologicalBlock.single_crossing
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalTopologicalBlock.south_connector

#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalTopologicalBlock.zero_section
