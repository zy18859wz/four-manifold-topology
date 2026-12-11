import SurfaceConcordance.MarkedTracks
import Mathlib.Topology.Connected.LocallyPathConnected

/-! The comparison of any two pointed models of the same subgroup is
forced by covering homotopy lifting. No normality is required. -/
noncomputable section
namespace SurfaceConcordance.SubgroupCover
open Topology Set Filter
universe u
variable {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {x : X} {H : Subgroup (FundamentalGroup X x)} (C D : SubgroupCover x H)

theorem total_locallyPathConnected : LocallyPathConnectedSpace C.Total := by
  refine ⟨fun z => ?_⟩
  rw [Filter.hasBasis_self]
  intro s hs
  obtain ⟨e,he,_⟩ := C.covering.isLocalHomeomorph z
  let z' : e.source := ⟨z,he⟩
  let := e.isOpenEmbedding_restrict.locallyPathConnectedSpace
  obtain ⟨U,hu,sub⟩ := (isOpen_isPathConnected_basis z').mem_iff.mp
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hs)
  refine ⟨Subtype.val '' U,?_,hu.2.2.image continuous_subtype_val,?_⟩
  · exact (e.open_source.isOpenEmbedding_subtypeVal.isOpenMap _ hu.1).mem_nhds ⟨z',hu.2.1,rfl⟩
  · exact image_subset_iff.mpr sub

theorem comparison_exists : ∃! F : C(C.Total,D.Total),
    F C.point = D.point ∧ (D.projection : D.Total → X) ∘ F = C.projection := by
  letI := C.total_locallyPathConnected
  apply D.covering.existsUnique_continuousMap_lifts_of_range_le (D.over.trans C.over.symm)
  rcases C with @⟨E,top,pc,p,hp,v,hv,im⟩
  subst x
  change (FundamentalGroup.map p v).range ≤ (FundamentalGroup.mapOfEq D.projection D.over).range
  have e : FundamentalGroup.mapOfEq p (rfl : p v = p v) = FundamentalGroup.map p v := by
    ext a
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [D.image_eq,← im,e]

def compareMap : C(C.Total,D.Total) := (comparison_exists C D).exists.choose

theorem compare_spec : compareMap C D C.point = D.point ∧
    (D.projection : D.Total → X) ∘ compareMap C D = C.projection :=
  (comparison_exists C D).exists.choose_spec

theorem compare_roundtrip : (compareMap D C).comp (compareMap C D) = ContinuousMap.id C.Total := by
  apply (comparison_exists C C).unique
  · exact ⟨(congrArg (compareMap D C) (compare_spec C D).1).trans (compare_spec D C).1,
      funext fun z => (congrFun (compare_spec D C).2 _).trans (congrFun (compare_spec C D).2 z)⟩
  · exact ⟨rfl,rfl⟩

def pointedHomeomorph : C.Total ≃ₜ D.Total where
  toFun := compareMap C D
  invFun := compareMap D C
  left_inv z := DFunLike.congr_fun (compare_roundtrip C D) z
  right_inv z := DFunLike.congr_fun (compare_roundtrip D C) z
  continuous_toFun := (compareMap C D).continuous
  continuous_invFun := (compareMap D C).continuous

theorem pointedHomeomorph_spec : pointedHomeomorph C D C.point = D.point ∧
    (D.projection : D.Total → X) ∘ pointedHomeomorph C D = C.projection := compare_spec C D
section Preferred
variable {S : Type*} [TopologicalSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
variable (f : C(S,X)) (v : S) (b : Path x (f v))
variable (K L : SubgroupCover x (surfaceImage f v b))

theorem compare_preferredPoint :
    compareMap K L (preferredPoint K.projection K.covering K.point f v (access f v b K)).val =
      (preferredPoint L.projection L.covering L.point f v (access f v b L)).val := by
  let γ := b.toContinuousMap
  have k : γ 0 = K.projection K.point := b.source.trans K.over.symm
  have l : γ 0 = L.projection L.point := b.source.trans L.over.symm
  let a := K.covering.liftPath γ K.point k
  have e : (compareMap K L).comp a = L.covering.liftPath γ L.point l := by
    apply (L.covering.eq_liftPath_iff' l).mpr
    refine ⟨funext (fun t => (congrFun (compare_spec K L).2 _).trans
      (congrFun (K.covering.liftPath_lifts γ K.point k) t)),?_⟩
    exact (congrArg (compareMap K L) (K.covering.liftPath_zero γ K.point k)).trans (compare_spec K L).1
  exact DFunLike.congr_fun e 1

theorem compare_preferred :
    (compareMap K L).comp (K.preferred f v b) = L.preferred f v b := by
  apply ContinuousMap.ext
  intro s
  apply congrFun (L.covering.eq_of_comp_eq ((compareMap K L).comp (K.preferred f v b)).continuous
    (L.preferred f v b).continuous _ v _) s
  · exact funext fun z => (congrFun (compare_spec K L).2 _).trans
      ((congrFun (K.preferred_spec f v b).2.1 z).trans (congrFun (L.preferred_spec f v b).2.1 z).symm)
  · exact (congrArg (compareMap K L) (K.preferred_spec f v b).1).trans
      ((compare_preferredPoint f v b K L).trans (L.preferred_spec f v b).1.symm)

theorem compare_trackLift {g : C(S,X)} (A : Track f g) :
    (compareMap K L).comp (A.liftFrom K.projection K.covering (K.preferred f v b) (K.preferred_spec f v b).2.1) =
      A.liftFrom L.projection L.covering (L.preferred f v b) (L.preferred_spec f v b).2.1 := by
  apply A.liftFrom_unique
  · intro z
    exact (congrFun (compare_spec K L).2 _).trans (A.liftFrom_projects _ _ _ _ _)
  · intro z
    exact (congrArg (compareMap K L) (A.liftFrom_start _ _ _ _ z)).trans (DFunLike.congr_fun (compare_preferred f v b K L) z)
end Preferred
end SurfaceConcordance.SubgroupCover
