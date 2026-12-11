import SurfaceConcordance.SevenStart
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology SmoothInterior Manifold GraphBuild.Stabilize
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) W] [ChartedSpace (Euc 4) Y]
    {K : Set Y} {L : Set X} {i : Y → X}

open Band.Family
variable [T2Space Y] [PathConnectedSpace Y] {j : X → W}

theorem Retained.factor (ret : Retained K i L j)
    (sub : i '' K ⊆ L) (ci : ContinuousOn i K)
    {x : Y} {w : W} (mem : x ∈ K) (base : j (i x) = w) :
    ∃ (m : ℕ) (R : Fin m → Leaf) (Old : Subgroup (FundamentalGroup W w))
      (M : Decomposition W w Y x (fun r => (R r).M) (fun r => (R r).p) Old),
      CarriesLoops (j ∘ i) K M.fillOld.into := by
  obtain ⟨_,loc,m,R,A,F,⟨E⟩,keep,_⟩ := ret
  have cj : ContinuousOn j L := fun y hy =>
    (loc y hy).contMDiffAt.continuousAt.continuousWithinAt
  have cont : ContinuousOn (j ∘ i) K := cj.comp ci (fun _ h => sub (mem_image_of_mem i h))
  let p := fun n => (R n).p
  let P := fun n => (R n).M
  let t := fun n => (R n).ext
  obtain ⟨hx,eq⟩ := keep x mem
  let o : A.remains := ⟨x,hx⟩
  have res (w : W) (e : F.base o = w) :
      ∃ (L : Subgroup (FundamentalGroup W w)) (M : Decomposition W w Y x P p L),
        M.old.v.val = w ∧ M.old.access.toContinuousMap = ContinuousMap.const I w ∧
        M.fillOld.access.toContinuousMap = ContinuousMap.const I x ∧
        ∀ z ∈ K, ∃ h : j (i z) ∈ M.old.U, M.fillOld.j ⟨j (i z),h⟩ = z := by
    subst w
    obtain ⟨L,M,pt,ac,left,_⟩ := presentation_of_extensions (𝓡 4) F E t o x p
    obtain ⟨h,jx⟩ := left o
    have je : M.fillOld.j M.old.v = x := by
      rw [show M.old.v = ⟨F.base o,h⟩ from Subtype.ext pt]
      exact jx
    let b : Path x (M.fillOld.j M.old.v) := (Path.refl x).cast rfl je
    refine ⟨L,{M with fillOld := {M.fillOld with access := b}},pt,ac,rfl,?_⟩
    intro z hz
    obtain ⟨hv,ez⟩ := keep z hz
    rw [← ez]
    exact left ⟨z,hv⟩
  obtain ⟨old,M,pt,ac,bc,recov⟩ := res w (eq.trans base)
  exact ⟨m,R,old,M,carries_on K (j ∘ i) cont mem base M pt ac bc recov⟩

end SurfaceConcordance.Sum.Glue.Six

