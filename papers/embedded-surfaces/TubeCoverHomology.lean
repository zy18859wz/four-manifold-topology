import EmbeddedSurfaces.Topology.RimIncidence
import WallMayerVietoris
import MeridionalComparison

/-! Removing a contractible member of an open cover of a contractible
space identifies the first homology of the overlap with that of the
other member by the actual inclusion, also in traversal-order groups. -/
noncomputable section
open Function Set Topology CategoryTheory CategoryTheory.Limits AlgebraicTopology TauCeti
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace EmbeddedSurfaces.Geometry.TubeCover
open RimIncidence TauCeti.HurewiczOne OAI.AlgebraicTopology.VanKampen
local notation "R" => ModuleCat.of ℤ ℤ
variable {X : Type} [TopologicalSpace X] [cx : ContractibleSpace X] {U V : Set X} [cv : ContractibleSpace V]
private theorem vanish {Y : Type} [TopologicalSpace Y] [ContractibleSpace Y] (n : ℕ) :
    IsZero ((integralHomology (n+1)).obj (TopCat.of Y)) :=
  isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of Y) (Nat.succ_ne_zero _)

include cx cv in
theorem homology_bijective (u : IsOpen U) (v : IsOpen V) (cover : U∪V=univ) (n : ℕ) :
    Bijective ((integralHomology (n+1)).map
      (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_left (s:=U) (t:=V))))) := by
  let l := ContinuousMap.inclusion (inter_subset_left (s:=U) (t:=V))
  let r := ContinuousMap.inclusion (inter_subset_right (s:=U) (t:=V))
  let m := SSet.mayerVietorisToBiprod R (TopCat.toSSet.map (TopCat.ofHom l)) (TopCat.toSSet.map (TopCat.ofHom r)) (n+1)
  let fst := biprod.fst (X:=(integralHomology (n+1)).obj (TopCat.of U)) (Y:=(integralHomology (n+1)).obj (TopCat.of V))
  have iso : IsIso m := TopCat.isIso_mayerVietorisToBiprod_of_isZero (X:=TopCat.of X) R u v cover
    (n+1) (vanish (Y:=X) (n+1)) (vanish (Y:=X) n)
  have proj : IsIso fst := by
    refine ⟨⟨biprod.inl,?_,biprod.inl_fst⟩⟩
    apply biprod.hom_ext
    · simp [fst]
    · exact (vanish (Y:=V) n).eq_of_tgt _ _
  have h := SSet.mayerVietorisToBiprod_fst R (TopCat.toSSet.map (TopCat.ofHom l))
    (TopCat.toSSet.map (TopCat.ofHom r)) (n+1)
  change m ≫ fst = (integralHomology (n+1)).map (TopCat.ofHom l) at h
  rw [←h]
  exact (asIso (m ≫ fst)).toLinearEquiv.bijective

omit [TopologicalSpace X] [ContractibleSpace X] in
private theorem ab_op {G H : Type} [Group G] [Group H] (f : G →* H)
    (h : Bijective (Group.Abelianization.map f)) : Bijective (Group.Abelianization.map f.op) := by
  let e := (MulEquiv.inv' G).abelianizationCongr
  let e' := (MulEquiv.inv' H).abelianizationCongr
  have agree (a : Group.Abelianization G) :
      Group.Abelianization.map f.op (e a)=e' (Group.Abelianization.map f a) := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
    change Group.Abelianization.of (MulOpposite.op (f x⁻¹))=Group.Abelianization.of (MulOpposite.op ((f x)⁻¹))
    rw [map_inv]
  have eqn : Group.Abelianization.map f.op = (fun a => e' (Group.Abelianization.map f (e.symm a))) := by
    funext a
    rw [←agree,e.apply_symm_apply]
  rw [eqn]
  exact e'.bijective.comp (h.comp e.symm.bijective)

include cx cv in
theorem ab_bijective [PathConnectedSpace U] [PathConnectedSpace ↥(U∩V)]
    (u : IsOpen U) (v : IsOpen V) (cover : U∪V=univ) (x : ↥(U∩V)) :
    Bijective (Group.Abelianization.map (onLoops
      (ContinuousMap.inclusion (inter_subset_left (s:=U) (t:=V))) x)) := by
  let f := ContinuousMap.inclusion (inter_subset_left (s:=U) (t:=V))
  let M := (integralHomology 1).map (TopCat.ofHom f)
  have hm : Bijective M := homology_bijective u v cover 0
  let A := hurewiczHomologyAddEquiv (X:=TopCat.of ↥(U∩V)) x
  let B := hurewiczHomologyAddEquiv (X:=TopCat.of U) (f x)
  apply ab_op (FundamentalGroup.map f x)
  have nat (a : Group.Abelianization (FundamentalGroup ↥(U∩V) x)) :
      M (A (.ofMul a))=B (.ofMul (Group.Abelianization.map (FundamentalGroup.map f x) a)) :=
    homologyMap_hurewiczHomologyAddEquiv (TopCat.ofHom f) (.ofMul a)
  constructor
  · intro a b h
    exact congrArg Additive.toMul (A.injective (hm.1 ((nat a).trans ((congrArg (fun z => B (.ofMul z)) h).trans (nat b).symm))))
  · intro b
    obtain ⟨z,hz⟩ := hm.2 (B (.ofMul b))
    obtain ⟨a,rfl⟩ := A.surjective z
    exact ⟨a.toMul,congrArg Additive.toMul (B.injective ((nat a.toMul).symm.trans hz))⟩

end EmbeddedSurfaces.Geometry.TubeCover
#print axioms EmbeddedSurfaces.Geometry.TubeCover.homology_bijective
#print axioms EmbeddedSurfaces.Geometry.TubeCover.ab_bijective
