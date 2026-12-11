import SurfaceConcordance.SevenIndexPull
import SurfaceConcordance.SevenBallCollapse
import SurfaceConcordance.SevenHistory

/-! Cutting out the entire preimage of the open summing disk leaves
a connected old side, for any finite connected covering. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]

theorem disk_sheets (p : C(E,X)) (cov : IsCoveringMap p)
    (D : Disks 4 Unit X) :
    ∃ s : ↥(p ⁻¹' {D.e () center}) → C(Disk,E),
      (∀ i, s i center = i.val) ∧ (∀ i x,p (s i x) = D.e () x) ∧
      (∀ i j x y,s i x = s j y → i = j ∧ x = y) ∧
      (∀ z x,p z = D.e () x → ∃ i,s i x = z) := by
  letI : ContractibleSpace Disk :=
    (convex_closedBall (0 : Euc 4) 1).contractibleSpace ⟨0,Metric.mem_closedBall_self (by norm_num)⟩
  letI : LocallyPathConnectedSpace Disk := (convex_closedBall (0 : Euc 4) 1).locallyPathConnectedSpace
  choose s initial proj using fun i : ↥(p ⁻¹' {D.e () center}) =>
    (cov.existsUnique_continuousMap_lifts (D.e ()) center i.val i.property).exists
  refine ⟨s,initial,fun i => congrFun (proj i),?_,?_⟩
  · intro i j x y e
    have eq : x = y := D.inj () ((congrFun (proj i) x).symm.trans
      ((congrArg p e).trans (congrFun (proj j) y)))
    subst y
    have h := cov.eq_of_comp_eq (s i).continuous (s j).continuous
      ((proj i).trans (proj j).symm) x e
    exact ⟨Subtype.ext ((initial i).symm.trans ((congrFun h center).trans (initial j))),rfl⟩
  · intro z x e
    obtain ⟨f,ini,pr⟩ := (cov.existsUnique_continuousMap_lifts (D.e ()) x z e).exists
    let i : ↥(p ⁻¹' {D.e () center}) := ⟨f center,congrFun pr center⟩
    have h := cov.eq_of_comp_eq (s i).continuous f.continuous
      ((proj i).trans pr.symm) center (initial i)
    exact ⟨i,(congrFun h x).trans ini⟩

theorem exterior_connected [T2Space E] [ConnectedSpace E] (p : C(E,X))
    (cov : IsCoveringMap p) (finite : ∀ x, Finite (p ⁻¹' {x}))
    (D : Disks 4 Unit X) (closed : IsClosed D.remains) :
    ConnectedSpace ↥(p ⁻¹' D.remains) := by
  obtain ⟨s,_,proj,inj,full⟩ := disk_sheets p cov D
  let A := p ⁻¹' D.remains
  let T := p ⁻¹' {D.e () center}
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  letI : Finite T := finite _
  letI := rimConnected
  let a : ↥T → Rim → ↥A := fun i z => ⟨s i (rim z),show p (s i (rim z)) ∈ D.remains by
    rw [proj]; exact (D.holds _ _).mpr (rim_norm z)⟩
  let G : Sum.Glue.Joined a (B:=fun _ => Disk) (fun _ => rim) E :=
    { base := Subtype.val
      limb := fun i => s i
      left := (closed.preimage p.continuous).isClosedEmbedding_subtypeVal
      right := fun i => (s i).continuous.isClosedEmbedding (fun x y h => (inj i i x y h).2)
      disj := fun i j h x y e => h (inj i j x y e).1
      seam := by
        intro i x y
        constructor
        · intro eq
          have hy : D.e () y ∈ D.remains := (eq ▸ (show p x.val ∈ D.remains from x.property) :
            p (s i y) ∈ D.remains) |> fun h => proj i y ▸ h
          let z : Rim := ⟨y.val,mem_sphere_zero_iff_norm.mpr ((D.holds () y).mp hy)⟩
          exact ⟨z,Subtype.ext eq.symm,rfl⟩
        · rintro ⟨z,rfl,rfl⟩
          rfl
      covers := by
        intro z
        by_cases h : p z ∈ D.remains
        · exact .inl ⟨⟨z,h⟩,rfl⟩
        obtain ⟨i,x,_,e⟩ := mem_iUnion.mp (not_not.mp h)
        obtain ⟨t,ht⟩ := full z x e.symm
        exact .inr ⟨t,x,ht⟩ }
  exact G.connected_base fun i => ((s i).continuous.comp rim_cont).subtype_mk _

theorem closed_old [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X]
    [T2Space X] [SecondCountableTopology X]
    {o : InteriorOrientation (𝓡 4) X} {b : C(Disk,space (𝓡 4) X)}
    (pos : PositiveInterior (𝓡 4) o b) (D : Disks 4 Unit X) (eq : ∀ x,D.e () x = (b x).val) :
    IsClosed D.remains := by
  letI := euclidean (𝓡 4) X
  letI := manifold (𝓡 4) X
  let T := GraphBuild.Stabilize.singletonDisk b pos.1
  obtain ⟨t⟩ := External.disk_extension (by decide) (𝓡 4) T (fun _ => pos.2.1)
  let d : Extension D :=
    { chart := fun _ => SmoothInterior.inclusion (𝓡 4) X ∘ t.chart ()
      emb := fun _ => (openEmbedding (𝓡 4) X).comp (t.emb ())
      disj := fun i j ne => (ne (Subsingleton.elim _ _)).elim
      agrees := fun _ x => (congrArg Subtype.val (t.agrees () x)).trans (eq x).symm }
  exact d.closed

end SurfaceConcordance.Sum.Glue.Six.History
