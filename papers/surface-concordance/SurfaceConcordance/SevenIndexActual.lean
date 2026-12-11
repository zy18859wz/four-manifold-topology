import SurfaceConcordance.SevenIndexPull
import SurfaceConcordance.SevenIndexCoverDouble
import SurfaceConcordance.SevenIndexBand
noncomputable section
namespace SurfaceConcordance.DiskBundle
open Set Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {π : C(E,B)}

namespace Double
variable (D : Double π)

theorem contracts_over [T2Space E] (z : D.Total) (r : I) :
    D.projection (D.contract (r,z)) = D.projection z := by
  obtain ⟨⟨x,y⟩,rfl⟩ := D.surj z
  rfl

theorem aspherical [T2Space E] (h : HasContractibleCover B) :
    HasContractibleCover D.Total := by
  obtain ⟨U,top,p,cov,onto,cu⟩ := h
  letI := top
  letI := cu
  let X := Pull p D.projection
  let f : C(X,U) := ⟨fun z => z.val.1,continuous_fst.comp continuous_subtype_val⟩
  let g : C(U,X) := ⟨fun x => ⟨(x,D.zeroSection (p x)),
    (DFunLike.congr_fun D.section_id (p x)).symm⟩,
    (continuous_id.prodMk (D.zeroSection.continuous.comp p.continuous)).subtype_mk _⟩
  let H : (ContinuousMap.id X).Homotopy (g.comp f) :=
    { toFun := fun z => ⟨(z.2.val.1,D.contract (z.1,z.2.val.2)),
        z.2.property.trans (D.contracts_over _ _).symm⟩
      continuous_toFun := by
        have c : Continuous (fun z : I × X => z.2.val) :=
          (show Continuous (fun z : X => z.val) from continuous_subtype_val).comp continuous_snd
        exact (c.fst.prodMk (D.contract.continuous.comp (continuous_fst.prodMk c.snd))).subtype_mk _
      map_zero_left := fun z => Subtype.ext (Prod.ext rfl (D.contract.apply_zero z.val.2))
      map_one_left := fun z => Subtype.ext (Prod.ext rfl ((D.contract.apply_one z.val.2).trans
        (congrArg D.zeroSection z.property.symm))) }
  let e : ContinuousMap.HomotopyEquiv X U := ⟨f,g,⟨H.symm⟩,ContinuousMap.Homotopic.refl _⟩
  refine ⟨X,inferInstance,forget p D.projection,pull_cover p D.projection cov,?_,e.contractibleSpace⟩
  intro y
  obtain ⟨x,hx⟩ := onto (D.projection y)
  exact ⟨⟨(x,y),hx⟩,rfl⟩

open Geometric
theorem initial_surface [T2Space E] [CompactSpace E] [PathConnectedSpace E]
    (r : I) (hr : 0 < r.val) (e : E) :
    let F := D.lift r
    let p := projectedHom π D.projection F (D.lift_over r) e
    let H := surfaceImage F e (Path.refl (F e))
    IsClosedEmbedding F ∧ D.projection.comp F = π ∧
    Function.Bijective p ∧ Function.Injective (FundamentalGroup.map F e) ∧
    H.map p = (D.character e).ker ∧ H = ((D.character e).comp p).ker ∧
    H.index = 2 ∧ H.Normal ∧ H ≠ ⊤ :=
  ⟨D.lift_closed r hr,D.lift_over r,D.embedded_index D.projection D.zeroSection
    D.contract D.section_id (D.lift r) (D.lift_over r) e⟩

end Double
end SurfaceConcordance.DiskBundle
