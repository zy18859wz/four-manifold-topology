import WallMayerVietoris
import EmbeddedSurfaces.Geometry.MarkedAnnulusPaths
import EmbeddedSurfaces.Geometry.SeedSmoothLevelSeparator

/-! Every two-sided open band about a separator between the ends of a
closed annulus carries the full integral angular class. The band may be
disconnected. This is a consequence of the middle Mayer–Vietoris map. -/
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits AlgebraicTopology TauCeti
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
set_option maxHeartbeats 1800000
attribute [local irreducible] EmbeddedSurfaces.Geometry.Seed.ProductMarking.actual
namespace EmbeddedSurfaces.Geometry.AnnulusSeparator
abbrev push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) (f : C(X,Y)) :=
  (integralHomology n).map (TopCat.ofHom f)
private theorem push_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (n : ℕ) (f : C(X,Y)) (g : C(Y,Z)) (x : Homology n X) :
    push n g (push n f x) = push n (g.comp f) x := by
  change ((integralHomology n).map (TopCat.ofHom f) ≫ (integralHomology n).map (TopCat.ofHom g)) x = _
  rw [←Functor.map_comp]; rfl

local notation "R" => ModuleCat.of ℤ ℤ
/-- Two representatives of the same homology class supported on opposite
members of an open cover give a representative on the overlap. -/
theorem overlap_class {X : Type} [TopologicalSpace X] {U V : Set X}
    (u : IsOpen U) (v : IsOpen V) (cover : U ∪ V = univ) (n : ℕ)
    (a : Homology n U) (b : Homology n V)
    (agree : push n (ContinuousMap.subtypeVal U) a=push n (ContinuousMap.subtypeVal V) b) :
    ∃ w : Homology n ↥(U ∩ V),
      push n (ContinuousMap.subtypeVal (U ∩ V)) w = push n (ContinuousMap.subtypeVal U) a := by
  let l := ContinuousMap.inclusion (inter_subset_left (s:=U) (t:=V))
  let r := ContinuousMap.inclusion (inter_subset_right (s:=U) (t:=V))
  let i := ContinuousMap.subtypeVal U
  let j := ContinuousMap.subtypeVal V
  let M := SSet.mayerVietorisToBiprod R (TopCat.toSSet.map (TopCat.ofHom l)) (TopCat.toSSet.map (TopCat.ofHom r)) n
  let J := SSet.mayerVietorisFromBiprod R (TopCat.toSSet.map (TopCat.ofHom i)) (TopCat.toSSet.map (TopCat.ofHom j)) n
  let il := biprod.inl (X:=(integralHomology n).obj (TopCat.of U)) (Y:=(integralHomology n).obj (TopCat.of V))
  let ir := biprod.inr (X:=(integralHomology n).obj (TopCat.of U)) (Y:=(integralHomology n).obj (TopCat.of V))
  let fst := biprod.fst (X:=(integralHomology n).obj (TopCat.of U)) (Y:=(integralHomology n).obj (TopCat.of V))
  let t := il a - ir b
  have e : J t=0 := by
    rw [show J t = J (il a) - J (ir b) from J.hom.map_sub _ _]
    rw [show J (il a)=push n i a from ConcreteCategory.congr_hom (SSet.inl_mayerVietorisFromBiprod ..) a,
      show J (ir b)=push n j b from ConcreteCategory.congr_hom (SSet.inr_mayerVietorisFromBiprod ..) b]
    exact sub_eq_zero.mpr agree
  have ex : M.hom.range = J.hom.ker := (TopCat.mayerVietoris_exact₂ (X:=TopCat.of X) R u v cover n).moduleCat_range_eq_ker
  obtain ⟨w,hw⟩ := ex.symm ▸ (show t ∈ J.hom.ker from e)
  have left : push n l w=a := by
    have eqn := ConcreteCategory.congr_hom (SSet.mayerVietorisToBiprod_fst R
      (TopCat.toSSet.map (TopCat.ofHom l)) (TopCat.toSSet.map (TopCat.ofHom r)) n) w
    change fst (M w)=push n l w at eqn
    rw [show M w=t from hw] at eqn
    rw [←eqn]
    change fst (il a - ir b) = a
    rw [fst.hom.map_sub,show fst (il a)=a from ConcreteCategory.congr_hom biprod.inl_fst a,
      show fst (ir b)=0 from ConcreteCategory.congr_hom biprod.inr_fst b,sub_zero]
  refine ⟨w,?_⟩
  change push n (i.comp l) w=_
  rw [←push_comp,left]

open MarkedAnnulusPaths
/-- Every integral angular class has a preimage on the strip, even when
the two open sides and their overlap are disconnected. -/
theorem band_surjective {U V : Set Cylinder} (u : IsOpen U) (v : IsOpen V) (cover : U ∪ V=univ)
    (up : ∀ z : Circle, ((z,1) : Cylinder)∈U)
    (lo : ∀ z : Circle, ((z,0) : Cylinder)∈V) (n : ℕ) :
    Surjective (push n (angular.comp (ContinuousMap.subtypeVal (U ∩ V)))) := by
  intro x
  let a : C(Circle,U) := ⟨fun z => ⟨(z,1),up z⟩,(edgeAt 1).continuous.subtype_mk _⟩
  let b : C(Circle,V) := ⟨fun z => ⟨(z,0),lo z⟩,(edgeAt 0).continuous.subtype_mk _⟩
  let H : (edgeAt 0).Homotopy (edgeAt 1) := {
    toFun := fun p => (p.2,p.1)
    continuous_toFun := continuous_swap
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }
  have eqn := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (f:=TopCat.ofHom (edgeAt 0)) (g:=TopCat.ofHom (edgeAt 1)) H R n
  have agree : push n (ContinuousMap.subtypeVal U) (push n a x) =
      push n (ContinuousMap.subtypeVal V) (push n b x) := by
    rw [push_comp,push_comp]
    exact (ConcreteCategory.congr_hom eqn x).symm
  obtain ⟨w,e⟩ := overlap_class u v cover n _ _ agree
  refine ⟨w,?_⟩
  rw [←push_comp,e,push_comp,push_comp]
  change (integralHomology n).map (𝟙 (TopCat.of Circle)) x=x
  exact ConcreteCategory.congr_hom ((integralHomology n).map_id (TopCat.of Circle)) x

/-- This holds on every open neighborhood of the zero fiber, however
thin or irregular its boundary. The two sides need no connectedness. -/
theorem neighborhood (f : C(Cylinder,ℝ)) (positive : ∀ z : Circle, 0 < f (z,1))
    (negative : ∀ z : Circle, f (z,0) < 0) {W : Set Cylinder} (op : IsOpen W)
    (inside : f ⁻¹' {0} ⊆ W) (n : ℕ) :
    Surjective (push n (angular.comp (ContinuousMap.subtypeVal W))) := by
  let U := W ∪ f ⁻¹' Ioi 0
  let V := W ∪ f ⁻¹' Iio 0
  have cover : U ∪ V = univ := by
    apply eq_univ_iff_forall.mpr; intro x
    rcases lt_trichotomy (f x) 0 with h|h|h
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inl (inside h))
    · exact Or.inl (Or.inr h)
  have inter : U ∩ V=W := by
    ext x
    constructor
    · rintro ⟨h|h,j|j⟩ <;> first | assumption | exact (lt_asymm (show 0<f x from h) (show f x<0 from j)).elim
    · exact fun h => ⟨Or.inl h,Or.inl h⟩
  have res := band_surjective (U:=U) (V:=V) (op.union (isOpen_Ioi.preimage f.continuous))
    (op.union (isOpen_Iio.preimage f.continuous)) cover (fun z => Or.inr (positive z)) (fun z => Or.inr (negative z)) n
  rwa [inter] at res

/-- In every marked physical annulus the same smooth regular level has
these angular surjections, simultaneously for every open neighborhood. -/
theorem marked (g : ℕ) (hg : 0<g) {ε : ℝ} (hε : 0<ε) (thin : ε<1/2) :
    ∃ f : Seed.Space → ℝ, ContDiff ℝ ∞ f ∧ Seed.SmoothLevel.Regular g f ∧
      (∀ x : Seed.surface g, dist (f x.val) (Seed.SmoothLevel.markedHeight g x) < ε) ∧
      ∀ (i : Seed.CircuitIndex.Color g) (θ : Circle ≃ₜ Seed.BoundaryCircles.Clock),
        let β := Seed.VerticalSourceCore.strip hg i θ
        ∀ (W : Set Cylinder), IsOpen W → {x | f (β x).val=0} ⊆ W →
          Surjective (push 1 (angular.comp (ContinuousMap.subtypeVal W))) := by
  obtain ⟨f,hf,reg,_,near,_,neg,pos,_⟩ := Seed.SmoothLevel.separator g hε thin
  refine ⟨f,hf,reg,near,?_⟩
  intro i θ β W op inside
  let F : C(Cylinder,ℝ) := ⟨fun z => f (β z).val,hf.continuous.comp (continuous_subtype_val.comp β.continuous)⟩
  have height (z : Cylinder) : (Seed.PageBoundary.surfaceEquiv g (β z)).val.2=z.2 :=
    congrArg Prod.snd ((Seed.ProductMarking.actual g).apply_symm_apply ((Seed.VerticalAnnuli.boundary g hg (i,θ z.1)).val,z.2))
  exact neighborhood F (fun z => pos _ (height (z,1))) (fun z => neg _ (height (z,0))) op inside 1

end EmbeddedSurfaces.Geometry.AnnulusSeparator
#print axioms EmbeddedSurfaces.Geometry.AnnulusSeparator.band_surjective

#print axioms EmbeddedSurfaces.Geometry.AnnulusSeparator.marked
