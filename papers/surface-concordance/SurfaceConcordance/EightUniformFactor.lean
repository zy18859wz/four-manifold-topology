import SurfaceConcordance.EightUniformStabilized

/-! Compare the character with every extension chosen by the stabilized
pair-dependent construction on the same closed-piece presentation. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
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

theorem Pinched.factor {c : C(W,Y)} (ret : Pinched K i L j c)
    (sub : i '' K ⊆ L) (ci : ContinuousOn i K)
    {x : Y} {w : W} (mem : x ∈ K) (base : j (i x) = w) :
    ∃ (m : ℕ) (R : Fin m → Leaf) (Old : Subgroup (FundamentalGroup W w))
      (M : Decomposition W w Y x (fun r => (R r).M) (fun r => (R r).p) Old),
      CarriesLoops (j ∘ i) K M.fillOld.into ∧
      ∀ (χ : FundamentalGroup Y x →* Bit) (ψ : FundamentalGroup W w →* Bit),
        ψ.comp M.fillOld.into = χ → (∀ i,ψ.comp (M.fillSide i).into = 1) →
        ∀ b : Path x (c w), ψ = χ.comp (surfaceHom c w b) := by
  obtain ⟨_,loc,m,R,A,F,⟨d,pin,hom⟩,⟨E⟩,keep,_⟩ := ret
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
        (∀ z ∈ K, ∃ h : j (i z) ∈ M.old.U, M.fillOld.j ⟨j (i z),h⟩ = z) ∧
        (d.comp (Sum.inclusion M.old.U)).Homotopic M.fillOld.j ∧
        ∀ i,∃ y : Y,(d.comp (Sum.inclusion (M.side i).U)).Homotopic (ContinuousMap.const _ y) := by
    subst w
    obtain ⟨L,M,⟨pt,ac,left,_⟩,old,side⟩ := star_presentation F E t o x p pin
    obtain ⟨h,jx⟩ := left o
    have je : M.fillOld.j M.old.v = x := by
      rw [show M.old.v = ⟨F.base o,h⟩ from Subtype.ext pt]
      exact jx
    let b : Path x (M.fillOld.j M.old.v) := (Path.refl x).cast rfl je
    refine ⟨L,{M with fillOld := {M.fillOld with access := b}},pt,ac,rfl,?_,old,side⟩
    intro z hz
    obtain ⟨hv,ez⟩ := keep z hz
    rw [← ez]
    exact left ⟨z,hv⟩
  obtain ⟨old,M,pt,ac,bc,recov,ol,si⟩ := res w (eq.trans base)
  exact ⟨m,R,old,M,carries_on K (j ∘ i) cont mem base M pt ac bc recov,
    fun _ _ a b u => agreement M hom ol si u a b⟩

end SurfaceConcordance.Sum.Glue.Six.History


