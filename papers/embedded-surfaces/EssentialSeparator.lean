import AnnulusSeparatorHomology
import SeedHomology
import Mathlib.Topology.TietzeExtension

/-! An essential connected component of a compact separator. A continuous
angular logarithm on a closed set extends to a neighborhood. The two end
circles and Mayer–Vietoris rule out a logarithm there. -/
noncomputable section
open Set Function Filter Topology CategoryTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
namespace EmbeddedSurfaces.Geometry.AnnulusSeparator
open MarkedAnnulusPaths
def HasAngle {X : Type} [TopologicalSpace X] (e : C(X,Circle)) : Prop :=
  ∃ l : C(X,ℝ), ∀ x, Circle.exp (l x)=e x

section Lift
variable {X : Type} [TopologicalSpace X] [NormalSpace X] (e : C(X,Circle))

/-- The angle of the residual ratio corrects a Tietze extension on a whole
open neighborhood of a closed set. -/
theorem lift_on_neighborhood {Z : Set X} (closed : IsClosed Z) (lift : HasAngle (e.restrict Z)) :
    ∃ W : Set X, IsOpen W ∧ Z ⊆ W ∧ HasAngle (e.restrict W) := by
  obtain ⟨l,hl⟩ := lift
  obtain ⟨L,matchL⟩ := l.exists_restrict_eq closed
  let ratio : C(X,Circle) := e / (Circle.exp.comp L)
  let W := {x | ((ratio x):ℂ) ∈ Complex.slitPlane}
  have cont : Continuous (fun x => ((ratio x):ℂ)) := continuous_subtype_val.comp ratio.continuous
  refine ⟨W,Complex.isOpen_slitPlane.preimage cont,?_,?_⟩
  · intro x hx
    have w := DFunLike.congr_fun matchL (⟨x,hx⟩ : Z)
    have z : Circle.exp (L x)=e x := (congrArg Circle.exp w).trans (hl ⟨x,hx⟩)
    change (((e x / Circle.exp (L x)):Circle):ℂ) ∈ Complex.slitPlane
    simp [z]
  · let a : C(W,ℝ) := ⟨fun x => Complex.arg ((ratio x.val):ℂ),
        Complex.continuousOn_arg.comp_continuous (cont.comp continuous_subtype_val) (fun x => x.property)⟩
    refine ⟨a+L.restrict W,fun x => ?_⟩
    change Circle.exp (Complex.arg ((ratio x.val):ℂ) + L x.val)=e x.val
    rw [Circle.exp_add,Circle.exp_arg]
    exact div_mul_cancel (e x.val) (Circle.exp (L x.val))
end Lift

private theorem clopen_around {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x : X) {U : Set X} (op : IsOpen U) (inside : connectedComponent x ⊆ U) :
    ∃ B : Set X, IsClopen B ∧ x ∈ B ∧ B ⊆ U := by
  let I := {s : Set X // IsClopen s ∧ x ∈ s}
  letI : Nonempty I := ⟨⟨univ,isClopen_univ,mem_univ x⟩⟩
  have dir : Directed (· ≥ ·) (fun s : I => s.val) := by
    rintro ⟨a,ha,xa⟩ ⟨b,hb,xb⟩
    exact ⟨⟨a∩b,ha.inter hb,xa,xb⟩,inter_subset_left,inter_subset_right⟩
  have sub : (⋂ s : I,s.val) ⊆ U := by rwa [←connectedComponent_eq_iInter_isClopen x]
  obtain ⟨i,hi⟩ := exists_subset_nhds_of_compactSpace dir (fun s : I => s.property.1.isClosed)
    (mem_nhdsSet_iff_forall.mpr (fun y hy => op.mem_nhds (sub hy)))
  exact ⟨i.val,i.property.1,i.property.2,hi⟩

private theorem glue_components {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (e : C(X,Circle)) (h : ∀ x : X, HasAngle (e.restrict (connectedComponent x))) :
    HasAngle e := by
  classical
  have piece (x : X) : ∃ B : Set X, IsClopen B ∧ x∈B ∧ ∃ l : C(X,ℝ), ∀ y∈B, Circle.exp (l y)=e y := by
    obtain ⟨U,op,sub,L,hL⟩ := lift_on_neighborhood e isClosed_connectedComponent (h x)
    obtain ⟨B,cb,mem,inc⟩ := clopen_around x op sub
    let f := L.comp (ContinuousMap.inclusion inc)
    obtain ⟨l,hl⟩ := f.exists_restrict_eq cb.isClosed
    exact ⟨B,cb,mem,l,fun y hy => (congrArg Circle.exp (DFunLike.congr_fun hl (⟨y,hy⟩ : B))).trans (hL ⟨y,inc hy⟩)⟩
  choose B cl atPoint l hl using piece
  obtain ⟨s,_,cover⟩ := isCompact_univ.elim_nhds_subcover B (fun x _ => (cl x).isOpen.mem_nhds (atPoint x))
  have patch (s : Finset X) : ∃ f : C(X,ℝ), ∀ x∈s, ∀ y∈B x, Circle.exp (f y)=e y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert x s _ ih =>
      obtain ⟨f,hf⟩ := ih
      let g : C(X,ℝ) := ⟨(B x).piecewise (l x) f,continuous_piecewise (by simp [(cl x).frontier_eq]) (l x).continuous.continuousOn f.continuous.continuousOn⟩
      refine ⟨g,?_⟩
      intro j hj y hy
      by_cases mem : y ∈ B x
      · simpa [g,Set.piecewise,mem] using hl x y mem
      · have js : j∈s := (Finset.mem_insert.mp hj).resolve_left (fun eq => mem (eq ▸ hy))
        simpa [g,Set.piecewise,mem] using hf j js y hy
  obtain ⟨f,hf⟩ := patch s
  refine ⟨f,fun x => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (mem_univ x))
  obtain ⟨mem,hx⟩ := mem_iUnion.mp hi
  exact hf i mem x hx

/-- A connected component of every continuous signed separator has angular
projection with no continuous real argument. No classification of curves
or assumptions about the number of components enter this result. -/
theorem essential_component (f : C(Cylinder,ℝ)) (positive : ∀ z : Circle, 0 < f (z,1))
    (negative : ∀ z : Circle, f (z,0) < 0) :
    let Z := f ⁻¹' {0}
    ∃ x : Z, ¬HasAngle ((angular.restrict Z).restrict (connectedComponent x)) := by
  let Z := f ⁻¹' {0}
  have closed : IsClosed Z := isClosed_singleton.preimage f.continuous
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp closed.isCompact
  change ∃ x : Z, ¬HasAngle ((angular.restrict Z).restrict (connectedComponent x))
  by_contra! all
  obtain ⟨W,op,sub,l,hl⟩ := lift_on_neighborhood angular closed (glue_components (angular.restrict Z) all)
  let gen := Seed.circleWinding.symm 1
  obtain ⟨w,hw⟩ := neighborhood f positive negative op sub 1 gen
  have eqn : angular.comp (ContinuousMap.subtypeVal W) = Circle.exp.comp l :=
    ContinuousMap.ext (fun x => (hl x).symm)
  have vanish := TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
    (ModuleCat.of ℤ ℤ) (TopCat.of ℝ) (show 1≠0 by decide)
  have zl : push 1 l w=0 := (ModuleCat.subsingleton_of_isZero vanish).elim .. 
  change Seed.hOne (angular.comp (ContinuousMap.subtypeVal W)) w=gen at hw
  rw [eqn,Seed.hOne_comp] at hw
  change Seed.hOne Circle.exp (push 1 l w)=gen at hw
  rw [zl,map_zero] at hw
  have bad := congrArg Seed.circleWinding hw
  exact zero_ne_one (by simpa [gen] using bad : (0:ℤ)=1)

end EmbeddedSurfaces.Geometry.AnnulusSeparator
#print axioms EmbeddedSurfaces.Geometry.AnnulusSeparator.essential_component
