import SurfaceConcordance.SevenBallUniform

/-! Connected sets through a seam, on the actual closed exteriors. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Set Filter Topology Geometric Manifold Exterior Sum.Glue
open scoped Manifold ContDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold

abbrev Rim4 := Sum.Glue.Rim
abbrev Disk4 := Sum.Glue.Disk

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [T2Space X] [T2Space Y]

/-- Remove the open ball from a connected subset containing the whole
closed ball. The subset need not itself be open or a manifold. -/
theorem connected_cut {D : Disks 4 Unit X} (E : Extension D) {L : Set X}
    (conn : IsConnected L) (inc : range (D.e ()) ⊆ L) :
    IsConnected {z : D.remains | z.val ∈ L} := by
  let A := {z : L | z.val ∈ D.remains}
  let b : A → L := Subtype.val
  let t : Disk4 → L := fun x => ⟨D.e () x,inc (mem_range_self _)⟩
  let u : Rim4 → A := fun z => ⟨t (rim z),(D.holds () _).mpr (rim_norm z)⟩
  have op : IsClosed A := E.closed.preimage continuous_subtype_val
  have ct : Continuous t := (D.e ()).continuous.subtype_mk _
  have it : Function.Injective t := fun x y h => D.inj () (congrArg Subtype.val h)
  have cu : Continuous u := (ct.comp rim_cont).subtype_mk _
  letI : CompactSpace Disk4 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let G : Joined (fun _ : Unit => u) (B:=fun _ => Disk4) (fun _ => rim) L :=
    { base := b
      limb := fun _ => t
      left := op.isClosedEmbedding_subtypeVal
      right := fun _ => ct.isClosedEmbedding it
      disj := fun i j ne => (ne (Subsingleton.elim i j)).elim
      seam := by
        intro _ x y
        constructor
        · intro h
          have hmem : (t y).val ∈ D.remains := h ▸ (show (b x).val ∈ D.remains from x.property)
          let z : Rim4 := ⟨y.val,mem_sphere_zero_iff_norm.mpr ((D.holds () y).mp hmem)⟩
          exact ⟨z,Subtype.ext h.symm,rfl⟩
        · rintro ⟨z,rfl,rfl⟩
          rfl
      covers := by
        intro y
        by_cases h : y.val ∈ D.remains
        · exact .inl ⟨⟨y,h⟩,rfl⟩
        have hu : y.val ∈ ⋃ i, D.e i '' {z | ‖z.val‖ < 1} := not_not.mp h
        obtain ⟨i,x,_,eq⟩ := mem_iUnion.mp hu
        exact .inr ⟨(),x,Subtype.ext eq⟩ }
  letI := rimConnected
  letI : ConnectedSpace L := isConnected_iff_connectedSpace.mp conn
  letI : ConnectedSpace A := G.connected_base (fun _ => cu)
  let j : A → D.remains := fun z => ⟨z.val.val,z.property⟩
  have cj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have rng : range j = {z : D.remains | z.val ∈ L} := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.val.property
    · intro h
      exact ⟨⟨⟨z.val,h⟩,z.property⟩,rfl⟩
  rw [← rng]
  exact isConnected_range cj

def passage {D : Disks 4 Unit X} {T : Disks 4 Unit Y} {ψ : Rim4 ≃ₜ Rim4}
    (G : Six.Step W D T ψ) (L : Set X) (R : Set Y) : Set W :=
  G.base '' {x | x.val ∈ L} ∪ G.limb () '' {y | y.val ∈ R}

theorem passage_connected {D : Disks 4 Unit X} {T : Disks 4 Unit Y} {ψ : Rim4 ≃ₜ Rim4}
    (G : Six.Step W D T ψ) (eD : Extension D) (eT : Extension T)
    {L : Set X} {R : Set Y} (lc : IsConnected L) (rc : IsConnected R)
    (left : range (D.e ()) ⊆ L) (right : range (T.e ()) ⊆ R) :
    IsConnected (passage G L R) := by
  apply IsConnected.union _
    ((connected_cut eD lc left).image G.base G.left.continuous.continuousOn)
    ((connected_cut eT rc right).image (G.limb ()) (G.right ()).continuous.continuousOn)
  letI := rimConnected
  obtain ⟨z⟩ := (inferInstance : Nonempty Rim4)
  exact ⟨_,⟨D.face (fun _ => ψ) () z,left (mem_range_self _),rfl⟩,
    ⟨T.face plain () z,right (mem_range_self _),(G.meet () z).symm⟩⟩

end SurfaceConcordance.GraphBuild.Stabilize
