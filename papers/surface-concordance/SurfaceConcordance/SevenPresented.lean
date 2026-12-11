import SurfaceConcordance.SevenCarry
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology SmoothInterior Manifold
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open Band.Family
variable {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i,TopologicalSpace (S i)]
    [∀ i,ChartedSpace (Euc 2) (S i)] [∀ i,IsManifold (𝓡 2) ∞ (S i)]
    [∀ i,T2Space (S i)] [∀ i,SecondCountableTopology (S i)] [∀ i,CompactSpace (S i)]
variable {k : ℕ} {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]
    {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim}
    {a : ∀ i,S i → Z} {g : ∀ i,S i → W}
    [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
    [∀ i,T2Space (P i)] [∀ i,ConnectedSpace (P i)]
    [ChartedSpace (Euc 4) W] [ChartedSpace (Euc 4) Z]
    [∀ i,ChartedSpace (Euc 4) (P i)] [∀ i,IsManifold (𝓡 4) ∞ (P i)]
    [∀ i,SecondCountableTopology (P i)] (p : ∀ i,P i)
    (seq : SmoothSequence a k P B φ W g)
    (smooth : ∀ i, DiskSmooth (𝓡 4) ((B i).e ())) 
include seq smooth in
theorem SmoothSequence.smooth_factor (K : Set Z) (cl : IsClosed K)
    (proper : K ≠ univ) (incl : ∀ i y, a i y ∈ K) (x : Z) (mem : x ∈ K) :
    ∃ j : Z → W, InjOn j K ∧ (∀ z ∈ K, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j z) ∧
      (∀ i y, j (a i y) = g i y) ∧
      ∃ (L : Subgroup (FundamentalGroup W (j x))) (M : Decomposition W (j x) Z x P p L),
        M.old.v.val = j x ∧ M.old.access.toContinuousMap = ContinuousMap.const I (j x) ∧
        M.fillOld.access.toContinuousMap = ContinuousMap.const I x ∧
        (∀ z ∈ K, ∃ h : j z ∈ M.old.U, M.fillOld.j ⟨j z,h⟩ = z) ∧
        CarriesLoops j K M.fillOld.into ∧ Function.Injective M.fillOld.into := by
  let _ := chart_pathConnected (M:=Z) (𝓡 4)
  let _ (i : Fin k) := chart_pathConnected (M:=P i) (𝓡 4)
  obtain ⟨A,F,j,⟨E⟩,_,safe,fix⟩ := seq.protect a cl ⟨x,mem⟩ proper incl
  have inj : InjOn j K := by
    intro z hz t ht e
    obtain ⟨_,⟨h,ez⟩,_⟩ := safe z hz
    obtain ⟨_,⟨h',et⟩,_⟩ := safe t ht
    exact congrArg Subtype.val (F.left.injective (ez.trans (e.trans et.symm)))
  have cont : ContinuousOn j K := fun z hz =>
    (safe z hz).2.2.contMDiffAt.continuousAt.continuousWithinAt
  refine ⟨j,inj,fun z hz => (safe z hz).2.2,fix,?_⟩
  let t (i) := (External.disk_extension (by decide) (𝓡 4) (B i) (fun _ => smooth i)).some
  obtain ⟨hx,eq⟩ := (safe x mem).2.1
  let o : A.remains := ⟨x,hx⟩
  have res (w : W) (e : F.base o = w) :
      ∃ (L : Subgroup (FundamentalGroup W w)) (M : Decomposition W w Z x P p L),
        M.old.v.val = w ∧ M.old.access.toContinuousMap = ContinuousMap.const I w ∧
        M.fillOld.access.toContinuousMap = ContinuousMap.const I x ∧
        ∀ z ∈ K, ∃ h : j z ∈ M.old.U, M.fillOld.j ⟨j z,h⟩ = z := by
    subst w
    obtain ⟨L,M,pt,ac,left,_⟩ := presentation_of_extensions (𝓡 4) F E t o x p
    obtain ⟨h,jx⟩ := left o
    have je : M.fillOld.j M.old.v = x := by
      rw [show M.old.v = ⟨F.base o,h⟩ from Subtype.ext pt]
      exact jx
    let b : Path x (M.fillOld.j M.old.v) := (Path.refl x).cast rfl je
    refine ⟨L,{M with fillOld := {M.fillOld with access := b}},pt,ac,rfl,?_⟩
    intro z hz
    obtain ⟨hv,ez⟩ := (safe z hz).2.1
    rw [← ez]
    exact left ⟨z,hv⟩
  obtain ⟨L,M,pt,ac,bc,recov⟩ := res _ eq
  exact ⟨L,M,pt,ac,bc,recov,carries_on K j cont mem rfl M pt ac bc recov,
    M.fillOld.into_injective M.inj_old⟩

end SurfaceConcordance.Sum.Glue.Six
