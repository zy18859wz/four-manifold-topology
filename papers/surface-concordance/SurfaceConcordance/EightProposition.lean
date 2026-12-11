import SurfaceConcordance.EightCompact

/-! Proposition 8.1 on the compact disk bundle of a nonorientable surface.
The external results do not supply the embeddings, patch, stabilization,
identification of the image groups, exteriors or persistence. -/
noncomputable section
namespace SurfaceConcordance.CompactExample
open Set Filter Topology Geometric Manifold Exterior Sum.Glue Sum.Glue.Six SmoothInterior
open Band Band.Family GraphBuild.Stabilize Handle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold round_connected
set_option Elab.async false
open DiskBundle
variable (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [CompactSpace B] [ConnectedSpace B] [ChartedSpace (Euc 2) B] [IsManifold (𝓡 2) ∞ B]


theorem proposition_8_1 (g : ℕ) (hg : 1 ≤ g) (gen : NonorientableGenus B (g+1)) (a c : Round) :
    ∃ E : Type, ∃ t : TopologicalSpace E, letI := t
    ∃ lp : LocallyPathConnectedSpace E, letI := lp
    ∃ haus : T2Space E, letI := haus
    ∃ comp : CompactSpace E, letI := comp
    ∃ pc : PathConnectedSpace E, letI := pc
    ∃ sc : SecondCountableTopology E, letI := sc
    ∃ ch : ChartedSpace (Euc 2) E, letI := ch
    ∃ sm : IsManifold (𝓡 2) ∞ E, letI := sm
    ∃ (o : OrientedAtlas 2 E) (π : C(E,B)) (D : Double π),
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π ∧ D.Reverses o ∧
      (∀ e, HasSurfaceGenus (S:=E) e g) ∧ D.Prepared ∧
      ∃ (_ : CompactSpace D.Total) (_ : ConnectedSpace D.Total)
        (_ : SecondCountableTopology D.Total) (_ : ChartedSpace (EuclideanHalfSpace 4) D.Total)
        (_ : IsManifold (𝓡∂ 4) ∞ D.Total),
        ((𝓡∂ 4).boundary D.Total).Nonempty ∧
        (∀ z : E × DiskBundle.Disk,D.q z ∈ (𝓡∂ 4).interior D.Total ↔ ‖z.2.val‖ < 1) ∧
        Stabilized D.Total π D.character a c := by
  obtain ⟨E,t,lp,haus,comp,pc,sc,ch,sm,o,π,D,loc,rev,rank,ready⟩ :=
    prepare_example B g hg gen
  letI := t
  letI := lp
  letI := haus
  letI := comp
  letI := pc
  letI := sc
  letI := ch
  letI := sm
  refine ⟨E,t,lp,haus,comp,pc,sc,ch,sm,o,π,D,loc,rev,rank,ready,?_⟩
  obtain ⟨cz,co,sz,asph,chart,man,⟨ori⟩,bd,inter,data⟩ := ready
  letI := cz
  letI := co
  letI := sz
  letI := chart
  letI := man
  exact ⟨cz,co,sz,chart,man,bd,inter,
    stabilize (Z:=D.Total) D ori bd asph o hg rank (ContinuousMap.id _) data a c⟩

end SurfaceConcordance.CompactExample
