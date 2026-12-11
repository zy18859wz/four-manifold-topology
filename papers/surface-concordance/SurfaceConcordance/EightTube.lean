import SurfaceConcordance.EightGluing
noncomputable section
namespace SurfaceConcordance.CompactExample
open Set Filter Topology Geometric Manifold Exterior Sum.Glue Sum.Glue.Six SmoothInterior
open Band Band.Family GraphBuild.Stabilize Handle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold round_connected
variable {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [ConnectedSpace X]
set_option Elab.async false

theorem tube_compact {f : C(S,X)} (T : Tube f) : IsCompact T.body := by
  letI : CompactSpace Disk2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have loc (s : S) : ∃ (V : Set S) (K : Set X), V ∈ 𝓝 s ∧ IsCompact K ∧
      ∀ y : T.body,T.π y ∈ V → y.val ∈ K := by
    obtain ⟨U,hs,op,e,eq⟩ := T.disks f s
    obtain ⟨V,n,cl,h⟩ := exists_mem_nhds_isClosed_subset (op.mem_nhds hs)
    letI := isCompact_iff_compactSpace.mp cl.isCompact
    let j : V → U := Set.inclusion h
    let k : ↥V × Disk2 → X := fun z => (e.symm (j z.1,z.2)).val.val
    have cj : Continuous j := continuous_subtype_val.subtype_mk _
    have ck : Continuous k :=
      (e.symm.continuous.comp ((cj.comp continuous_fst).prodMk continuous_snd)).subtype_val.subtype_val
    refine ⟨V,range k,n,isCompact_range ck,?_⟩
    intro y hy
    let z : ↥(T.π ⁻¹' U) := ⟨y,h hy⟩
    refine ⟨(⟨T.π y,hy⟩,(e z).2),?_⟩
    change (e.symm (j ⟨T.π y,hy⟩,(e z).2)).val.val = y.val
    rw [show j ⟨T.π y,hy⟩ = (e z).1 from Subtype.ext (eq z).symm,Prod.mk.eta,e.symm_apply_apply]
  choose V K nh c sub using loc
  obtain ⟨t,_,cover⟩ := isCompact_univ.elim_nhds_subcover V (fun y _ => nh y)
  have big := t.finite_toSet.isCompact_biUnion (fun s _ => c s)
  apply big.of_isClosed_subset T.closed
  intro y hy
  obtain ⟨s,hs⟩ := mem_iUnion.mp (cover (mem_univ (T.π ⟨y,hy⟩)))
  obtain ⟨m,h⟩ := mem_iUnion.mp hs
  exact mem_biUnion m (sub s ⟨y,hy⟩ h)

end SurfaceConcordance.CompactExample
