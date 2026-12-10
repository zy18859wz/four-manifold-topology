import MarkedEssentialLevel
/-! Additivity of obstructions to joining the two ends of a cylinder after
removing disjoint closed sets. In a Mayer–Vietoris cover containing an
entire end circle in one member, the H₁ boundary is zero. Thus H₀ of the
overlap detects whether the endpoint classes agree in both members. -/
noncomputable section
open Set Function Topology CategoryTheory Limits AlgebraicTopology TauCeti
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace EmbeddedSurfaces.Geometry.AnnulusSeparator
open MarkedAnnulusPaths
local notation "R" => ModuleCat.of ℤ ℤ
private abbrev pt {X : Type} [TopologicalSpace X] (x : X) :=
  singularHomology₀Section (X:=TopCat.of X) R x

private theorem points {X : Type} [TopologicalSpace X] {x y : X} :
    pt x=pt y ↔ Joined x y := by
  classical
  constructor
  · intro eqn
    by_contra nope
    have ne : ZerothHomotopy.mk x ≠ ZerothHomotopy.mk y := fun e => nope (Quotient.exact e)
    let w : (∐ fun _ : ZerothHomotopy X => R) ⟶ R :=
      Sigma.desc (fun j => if j=ZerothHomotopy.mk x then 𝟙 R else 0)
    have h := congrArg (fun a => a ≫ ((TopCat.of X).singularHomology₀Iso R).hom ≫ w) eqn
    simp only [←Category.assoc,pt,singularHomology₀Section_singularHomology₀Iso_hom,w,Sigma.ι_comp_desc,
      ite_eq_right ne.symm] at h
    exact one_ne_zero (ConcreteCategory.congr_hom h (1:ℤ))
  · rintro ⟨p⟩
    apply (cancel_mono ((TopCat.of X).singularHomology₀Iso R).hom).mp
    simp only [pt,singularHomology₀Section_singularHomology₀Iso_hom,ZerothHomotopy.sound p]

private theorem end_surjective {U : Set Cylinder} (endIn : ∀ z : Circle, (z,(1:unitInterval))∈U) :
    Surjective (push 1 (ContinuousMap.subtypeVal U)) := by
  let r : C(Cylinder,U) := ⟨fun z => ⟨(z.1,1),endIn z.1⟩,(continuous_fst.prodMk continuous_const).subtype_mk _⟩
  let i := ContinuousMap.subtypeVal U
  let H : (ContinuousMap.id Cylinder).Homotopy (i.comp r) := {
    toFun := fun (t,z) => (z.1,Icc.convexComb z.2 1 t)
    continuous_toFun := by fun_prop
    map_zero_left := by intro z; simp
    map_one_left := by intro z; simp [i,r] }
  have h := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f:=TopCat.ofHom (ContinuousMap.id Cylinder)) (g:=TopCat.ofHom (i.comp r)) H R 1
  intro a
  refine ⟨push 1 r a,?_⟩
  change ((integralHomology 1).map (TopCat.ofHom r) ≫ (integralHomology 1).map (TopCat.ofHom i)) a=a
  rw [←Functor.map_comp]
  exact (ConcreteCategory.congr_hom h a).symm.trans (ConcreteCategory.congr_hom ((integralHomology 1).map_id _) a)

/-- Paths in both members can be replaced by a path in the overlap when
one member contains an end circle. -/
theorem joined_inter {U V : Set Cylinder} (u : IsOpen U) (v : IsOpen V)
    (cover : U ∪ V=univ) (endIn : ∀ z : Circle, (z,(1:unitInterval))∈U)
    (x y : ↥(U ∩ V)) (pu : Joined (⟨x.val,x.property.1⟩ : U) ⟨y.val,y.property.1⟩)
    (pv : Joined (⟨x.val,x.property.2⟩ : V) ⟨y.val,y.property.2⟩) : Joined x y := by
  let l := ContinuousMap.inclusion (inter_subset_left (s:=U) (t:=V))
  let r := ContinuousMap.inclusion (inter_subset_right (s:=U) (t:=V))
  let i := ContinuousMap.subtypeVal U
  let j := ContinuousMap.subtypeVal V
  let M := SSet.mayerVietorisToBiprod R (TopCat.toSSet.map (TopCat.ofHom l)) (TopCat.toSSet.map (TopCat.ofHom r)) 0
  let J := SSet.mayerVietorisFromBiprod R (TopCat.toSSet.map (TopCat.ofHom i)) (TopCat.toSSet.map (TopCat.ofHom j)) 1
  let d := TopCat.mayerVietorisδ (X:=TopCat.of Cylinder) R u v cover 1 0
  have ep : Epi (push 1 i) := (ModuleCat.epi_iff_surjective _).mpr (end_surjective endIn)
  letI : Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom i)) R 1) := ep
  letI ej : Epi J := epi_of_epi_fac (SSet.inl_mayerVietorisFromBiprod R
    (TopCat.toSSet.map (TopCat.ofHom i)) (TopCat.toSSet.map (TopCat.ofHom j)) 1)
  have zeroJD : J ≫ d=0 := TopCat.mayerVietorisFromBiprod_δ (X:=TopCat.of Cylinder) R u v cover 1 0
  have hd : d=0 := (cancel_epi J).mp (zeroJD.trans (by simp : (0 : _ ⟶ _) = J ≫ 0))
  letI hm : Mono M := (TopCat.mayerVietoris_exact₁ (X:=TopCat.of Cylinder) R u v cover 1 0).mono_g hd
  apply points.mp
  apply (cancel_mono M).mp
  apply biprod.hom_ext
  · simp only [Category.assoc,M,SSet.mayerVietorisToBiprod_fst]
    change pt x ≫ push 0 l=pt y ≫ push 0 l
    exact (singularHomology₀Section_naturality R (TopCat.ofHom l) x).trans ((points.mpr pu).trans (singularHomology₀Section_naturality R (TopCat.ofHom l) y).symm)
  · simp only [Category.assoc,M,SSet.mayerVietorisToBiprod_snd,Preadditive.comp_neg]
    congr 1
    exact (singularHomology₀Section_naturality R (TopCat.ofHom r) x).trans ((points.mpr pv).trans (singularHomology₀Section_naturality R (TopCat.ofHom r) y).symm)

end EmbeddedSurfaces.Geometry.AnnulusSeparator
#print axioms EmbeddedSurfaces.Geometry.AnnulusSeparator.joined_inter
