import EssentialSeparator
import EmbeddedSurfaces.Geometry.SeedSmoothLevelCharts
import Mathlib.Topology.Homotopy.Lifting

/-! The actual marked annular zero locus carries a loop of nonzero angular
class. The inclusion into the smooth joint level is an open embedding. -/
noncomputable section
open Set Function Topology
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace EmbeddedSurfaces.Geometry.AnnulusSeparator
open MarkedAnnulusPaths Seed
attribute [local irreducible] ProductMarking.actual

theorem nontrivial_loop {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    [PathConnectedSpace X] (e : C(X,Circle)) (x : X) (essential : ¬HasAngle e) :
    ∃ w : FundamentalGroup X x, FundamentalGroup.map e x w ≠ 1 := by
  by_contra! zero
  let u := Complex.arg ((e x):ℂ)
  have mark : Circle.exp u=e x := Circle.exp_arg _
  obtain ⟨L,⟨_,eqn⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le mark
    (f:=e) (fun _ ⟨w,hw⟩ => hw ▸ zero w ▸ Subgroup.one_mem _)
  exact essential ⟨L,fun y => congrFun eqn y⟩

variable {g : ℕ} (hg : 0<g) (i : CircuitIndex.Color g) (θ : Circle ≃ₜ BoundaryCircles.Clock)
    (D : SmoothLevel.Data g)

abbrev stripMap := VerticalSourceCore.strip hg i θ
def stripZero := {z : Cylinder | D.f (stripMap hg i θ z).val=0}
def intoCurve : C(stripZero hg i θ D,D.Curve) :=
  ⟨fun z => ⟨(stripMap hg i θ z.val).val,Prod.ext (stripMap hg i θ z.val).property z.property⟩,
    (continuous_subtype_val.comp ((stripMap hg i θ).continuous.comp continuous_subtype_val)).subtype_mk _⟩

theorem intoCurve_open
    (thin : ∀ z : stripZero hg i θ D, (z.val.2:ℝ)∈Ioo (1/3:ℝ) (2/3)) :
    IsOpenEmbedding (intoCurve hg i θ D) := by
  let β := stripMap hg i θ
  let c := VerticalTopologicalBlock.cylinder hg i θ
  let toS : C(D.Curve,surface g) := ⟨fun p => ⟨p.val,congrArg Prod.fst p.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  have hβ : Injective β := by
    intro a b eqn
    have h := (VerticalAnnuli.embedded g hg).injective eqn
    change ((i,θ a.1),a.2)=((i,θ b.1),b.2) at h
    exact Prod.ext (θ.injective (congrArg (fun v => v.1.2) h)) (congrArg (fun v : (CircuitIndex.Color g × BoundaryCircles.Clock) × unitInterval => v.2) h)
  have emb : IsEmbedding (intoCurve hg i θ D) := by
    have hZ : IsClosed (stripZero hg i θ D) :=
      isClosed_singleton.preimage (D.smooth.continuous.comp (continuous_subtype_val.comp β.continuous))
    letI : CompactSpace (stripZero hg i θ D) := isCompact_iff_compactSpace.mp hZ.isCompact
    exact ((intoCurve hg i θ D).continuous.isClosedEmbedding
      (fun a b h => Subtype.ext (hβ (Subtype.ext (congrArg (fun p : D.Curve => p.val) h))))).isEmbedding
  have img : range (intoCurve hg i θ D)=toS ⁻¹' range c := by
    ext p
    constructor
    · rintro ⟨z,rfl⟩
      let y : PageCover.Middle := ⟨z.val.2.val,thin z⟩
      refine ⟨(z.val.1,VerticalTopologicalBlock.transverse.symm y),?_⟩
      change β (z.val.1,VerticalTopologicalBlock.height _)=β z.val
      apply congrArg β
      refine Prod.ext ?_ ?_
      · rfl
      exact Subtype.ext (congrArg (fun t : PageCover.Middle => t.val) (VerticalTopologicalBlock.transverse.apply_symm_apply y))
    · rintro ⟨⟨a,b⟩,h⟩
      let z : Cylinder := (a,VerticalTopologicalBlock.height b)
      have eqn : β z=toS p := h
      have hz : z∈stripZero hg i θ D := (congrArg (fun x : surface g => D.f x.val) eqn).trans (congrArg Prod.snd p.property)
      exact ⟨⟨z,hz⟩,Subtype.ext (congrArg (fun q : surface g => q.val) eqn)⟩
  exact ⟨emb,img ▸ (VerticalTopologicalBlock.cylinder_open hg i θ).isOpen_range.preimage toS.continuous⟩

/-- One regular function works for all the vertical strips. In each strip
a loop on one connected component has nontrivial image in the circle. -/
theorem marked_essential (g : ℕ) (hg : 0<g) :
    ∃ D : SmoothLevel.Data g,
      ∀ (i : CircuitIndex.Color g) (θ : Circle ≃ₜ BoundaryCircles.Clock),
      IsOpenEmbedding (intoCurve hg i θ D) ∧
      ∃ x : stripZero hg i θ D, ∃ w : FundamentalGroup (connectedComponent x) ⟨x,mem_connectedComponent⟩,
        FundamentalGroup.map ((angular.restrict (stripZero hg i θ D)).restrict (connectedComponent x))
          ⟨x,mem_connectedComponent⟩ w ≠ 1 := by
  obtain ⟨f,hf,reg,_,_,near,neg,pos,_⟩ := SmoothLevel.separator g (ε:=(1/12:ℝ)) (by norm_num) (by norm_num)
  let D : SmoothLevel.Data g := ⟨f,hf,reg⟩
  refine ⟨D,?_⟩
  intro i θ
  let β := stripMap hg i θ
  have ht (z : Cylinder) : (PageBoundary.surfaceEquiv g (β z)).val.2=z.2 :=
    congrArg Prod.snd ((ProductMarking.actual g).apply_symm_apply ((VerticalAnnuli.boundary g hg (i,θ z.1)).val,z.2))
  have emb := intoCurve_open hg i θ D (fun z => by
    have k := (abs_lt.mp (near (β z.val) z.property).1)
    unfold SmoothLevel.markedHeight at k
    change -(1/12:ℝ)<((PageBoundary.surfaceEquiv g (β z.val)).val.2:ℝ)-1/2 ∧ ((PageBoundary.surfaceEquiv g (β z.val)).val.2:ℝ)-1/2<1/12 at k
    rw [ht] at k
    constructor <;> linarith)
  refine ⟨emb,?_⟩
  let F : C(Cylinder,ℝ) := ⟨fun z => f (β z).val,hf.continuous.comp (continuous_subtype_val.comp β.continuous)⟩
  obtain ⟨x,hx⟩ := essential_component F (fun z => pos _ (ht (z,1))) (fun z => neg _ (ht (z,0)))
  letI : LocallyPathConnectedSpace D.Curve := ChartedSpace.locallyPathConnectedSpace ℝ D.Curve
  letI : LocallyPathConnectedSpace (stripZero hg i θ D) := emb.locallyPathConnectedSpace
  change ∃ x : stripZero hg i θ D, _ 
  refine ⟨x,?_⟩
  change ¬HasAngle ((angular.restrict (stripZero hg i θ D)).restrict (connectedComponent (x : stripZero hg i θ D))) at hx
  let y : stripZero hg i θ D := x
  let X := connectedComponent y
  letI : LocallyPathConnectedSpace X := (isOpen_connectedComponent (x:=y)).locallyPathConnectedSpace
  letI : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr (isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x:=y)))
  exact nontrivial_loop _ _ hx
end EmbeddedSurfaces.Geometry.AnnulusSeparator
#print axioms EmbeddedSurfaces.Geometry.AnnulusSeparator.marked_essential
