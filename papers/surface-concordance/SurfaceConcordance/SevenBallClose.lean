import SurfaceConcordance.SevenBallGlue

/-! Fill in the rim of an exterior map, preserving all germs on the open exterior. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Set Filter Topology Geometric Manifold Exterior Sum.Glue
open scoped Manifold ContDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
    [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) W] [T2Space X]

theorem ExteriorMap.close {D : Disks 4 Unit X} {q : D.remains → W} {i : X → W}
    (h : ExteriorMap D q i) :
    ∃ k : X → W, (∀ z : D.remains, k z.val = q z) ∧
      (∀ z ∉ range (D.e ()), IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ k z) ∧
      EqOn k i (range (D.e ()))ᶜ := by
  classical
  let k : X → W := fun x => if hx : x ∈ D.remains then q ⟨x,hx⟩ else i x
  have same (z : D.remains) : k z.val = q z := by simp only [k,dif_pos z.property]
  have eq : EqOn k i (range (D.e ()))ᶜ := by
    intro z hz
    exact (same ⟨z,outside_remains D hz⟩).trans (h z hz).1.symm
  refine ⟨k,same,?_,eq⟩
  intro z hz
  obtain ⟨Φ,hz',m⟩ := (h z hz).2
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have op := (isCompact_range (D.e ()).continuous).isClosed.isOpen_compl
  let e := Φ.toOpenPartialHomeomorph.restrOpen _ op
  let Ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) X W ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono (fun _ hx => hx.1)
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono (fun _ hx => hx.1) }
  exact ⟨Ψ,⟨hz',hz⟩,fun _ hu => (eq hu.2).trans (m hu.1)⟩

end SurfaceConcordance.GraphBuild.Stabilize
