import SurfaceConcordance.NineMuGeoBoundary
import SurfaceConcordance.NineMuAlg
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Geometric Raised Filter Topology Manifold Set FamilyLocus
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
  [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
  [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
  {f g : C(S,X)} (T : I → Track (flat f) (flat g))
attribute [local instance] GraphBuild.Separation.angularAtlas GraphBuild.Separation.angularManifold

variable (reg : RegularFamily T)
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    (s : S) {x : X} (b : Path x (f s))
    (fi : Function.Injective f) (gi : Function.Injective g)
    (i₀ : IsCircleImmersion (T 0).map) (i₁ : IsCircleImmersion (T 1).map)
    (tr₀ : ∀ r, HeightSigns.frameVolume (frame (T 0) o w r) ≠ 0)
    (tr₁ : ∀ r, HeightSigns.frameVolume (frame (T 1) o w r) ≠ 0)
private theorem oFinite {M Y : Type*} {a : M → Y} [Finite (UnorderedDouble a)] :
    Finite (OrderedDouble a) := by
  classical
  let j : UnorderedDouble a × Bool → OrderedDouble a := fun z => if z.2 then z.1.out.swap else z.1.out
  apply Finite.of_surjective j
  intro z
  rcases (forgetOrder_eq_iff _ _).mp (Quotient.out_eq (forgetOrder z)) with h|h
  · exact ⟨(forgetOrder z,false),h⟩
  · exact ⟨(forgetOrder z,true),h⟩

include reg fi gi tr₀ tr₁ in
theorem signed_boundary [Finite (UnorderedDouble (T 0).map)] [Finite (UnorderedDouble (T 1).map)]
    (i) (hi : i ≠ SignedTarget.unitIndex _) :
    fiberSigned (T 0) o w s b i = fiberSigned (T 1) o w s b i := by
  classical
  let U := {q | familyIndex T reg.1.continuous s b q = i}
  obtain ⟨e,_,pair⟩ := External.synchronized_oriented_arcs T reg fi gi o w tr₀ tr₁ U
    ((familyIndex_lc T reg.1.continuous s b).isClopen_fiber i).isOpen
    (compact_fiber T reg.1.continuous s b i hi)
  letI := oFinite (a:=(T 0).map)
  letI := oFinite (a:=(T 1).map)
  letI := Fintype.ofFinite (Faces T reg 0 U)
  letI := Fintype.ofFinite (Faces T reg 1 U)
  let σ := edgeSign T o w reg U
  have h : (∑ z, σ z) = -(∑ z, σ z) := by
    calc
      _ = ∑ z, σ (e z) := (Equiv.sum_comp e σ).symm
      _ = ∑ z, -(σ z) := Finset.sum_congr rfl fun z _ => (pair z).2.2
      _ = _ := Finset.sum_neg_distrib _
  rw [Fintype.sum_sum_type] at h
  change (∑ z : Faces T reg 0 U, -sign (T 0) o w z.val) + (∑ z : Faces T reg 1 U, sign (T 1) o w z.val) =
    -((∑ z : Faces T reg 0 U, -sign (T 0) o w z.val) + (∑ z : Faces T reg 1 U, sign (T 1) o w z.val)) at h
  rw [Finset.sum_neg_distrib] at h
  change (∑ z : Faces T reg 0 U, sign (T 0) o w z.val) = ∑ z : Faces T reg 1 U, sign (T 1) o w z.val
  omega

include reg i₀ i₁ fi gi tr₀ tr₁ in
theorem parity_boundary [Finite (UnorderedDouble (T 0).map)] [Finite (UnorderedDouble (T 1).map)]
    (i) (hi : i ≠ SignedTarget.unitIndex _) (hs : SignedTarget.reverse _ i = i) :
    (Nat.card (Full.unorderedFiber (T 0) s b i) : ZMod 2) = Nat.card (Full.unorderedFiber (T 1) s b i) := by
  classical
  let K := coverFor s b
  let p := productProjection K.projection
  let hp := productProjection_covering K.projection K.covering
  let v := (K.point,(0:ℝ))
  let A := familyMap T reg.1.continuous
  let L := familyLifted T reg.1.continuous s b
  have hL : ∀ z, p (L z) = (A z).1 := fun z => lifted_proj (T z.1) s b z.2
  let eqi := indices _ _ _ (product_image K.projection K.point)
  let D : Coordinate (pointedSubgroup p v) := ⟨eqi.symm i,by
    apply eqi.injective
    change index K.projection K.point (reverseLabel _ (eqi.symm i)) = eqi (eqi.symm i)
    rw [index_reverse,show index K.projection K.point (eqi.symm i) = i from eqi.apply_symm_apply i,
      eqi.apply_symm_apply,hs],fun h => hi (by
        rw [← eqi.apply_symm_apply i,h]
        exact split_unit _ _ _ (product_image K.projection K.point))⟩
  let lab := familyLabel p v A L hL
  let C := locus lab D
  let B := familyBoundary p v A L hL D
  letI := chart_locallyPathConnected (M:=X) (𝓡 4)
  letI := chart_locallyPathConnected (M:=Raised.Circle) 𝓘(ℝ,ℝ)
  letI := compact_family_locus p v A L hL D hp
  have cht := External.synchronized_halfline_charts T reg fi gi
    (External.sheets_normal_of_det _ o w fi gi i₀ tr₀) (External.sheets_normal_of_det _ o w fi gi i₁ tr₁)
  have ch : HalfLineCharts (UnorderedDouble (total A)) {u | parameter A u = 0 ∨ parameter A u = 1} :=
    halfline_descend OrderedDouble.isCoveringMap_forgetOrder.isLocalHomeomorph Quotient.mk_surjective cht
  have op := (isClopen_locus lab D (familyLabel_swap p v A L hL) (familyLabel_lc p v A L hL hp)).isOpen
  have ev := External.compact_halfline_boundary C B
    (halfline_along op.isOpenEmbedding_subtypeVal.isLocalHomeomorph ch)
  have matchEnd (r : I) : Full.unorderedFiber (T r) s b i ≃ locus (endLabel p v A L hL r) D :=
    Equiv.subtypeEquivRight fun u => by
      apply exists_congr
      intro z
      apply and_congr_right
      intro _
      change eqi (endLabel p v A L hL r z) = i ↔ endLabel p v A L hL r z = eqi.symm i
      exact eqi.eq_symm_apply.symm
  let e := (Equiv.sumCongr (matchEnd 0) (matchEnd 1)).trans (boundaryHomeo p v A L hL D).toEquiv
  rw [← Nat.card_congr e,Nat.card_sum] at ev
  obtain ⟨k,hk⟩ := ev
  have he := congrArg (fun n : ℕ => (n : ZMod 2)) hk
  simp only [Nat.cast_add,ZModModule.add_self] at he
  exact add_left_cancel (a := (Nat.card (Full.unorderedFiber (T 0) s b i) : ZMod 2))
    (by simpa only [ZModModule.add_self] using he.symm)

end SurfaceConcordance.Qiao.Full
