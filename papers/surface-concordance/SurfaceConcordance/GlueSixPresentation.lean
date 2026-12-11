import SurfaceConcordance.GlueSixSequence

/-! The actual star quotient and the complete original-factor calculation
at a retained surface basepoint, for arbitrary finite attachment histories. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open scoped MonoidAlgebra
open Monoid.CoprodI

section
variable {k : ℕ} {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z]
    {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    {A : Disks 4 (Fin k) Z} {B : ∀ i,Disks 4 Unit (P i)}
    {φ : Fin k → Rim ≃ₜ Rim} (F : ClosedSum W A B φ)

def quotient : (A.remains ⊕ (Σ i,(B i).remains)) → W :=
  Sum.elim F.base (fun y => F.limb y.1 y.2)

theorem isGluing : IsGluing (A:=A) (B:=B) φ (quotient F) where
  left _ _ h := F.left.isEmbedding.injective h
  right i _ _ h := (F.right i).isEmbedding.injective h
  separate := F.disj
  boundary := F.seam
  quotient := by
    have c : Continuous (quotient F) :=
      continuous_sum_dom.mpr ⟨F.left.continuous,continuous_sigma_iff.mpr
        fun i => (F.right i).continuous⟩
    refine isQuotientMap_iff_isClosed.mpr ⟨?_,fun _ => ⟨fun h => h.preimage c,fun h =>
      F.closed (h.preimage continuous_inl)
        (fun i => h.preimage (continuous_inr.comp continuous_sigmaMk))⟩⟩
    intro w
    rcases F.covers w with ⟨x,h⟩|⟨i,y,h⟩
    · exact ⟨.inl x,h⟩
    · exact ⟨.inr ⟨i,y⟩,h⟩

end

variable {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i,TopologicalSpace (S i)]
    [∀ i,ChartedSpace (Euc 2) (S i)] [∀ i,IsManifold (𝓡 2) ∞ (S i)]
    [∀ i,T2Space (S i)] [∀ i,SecondCountableTopology (S i)] [∀ i,CompactSpace (S i)]
variable {k : ℕ} {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]
    {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim}
    {a : ∀ i,S i → Z} {g : ∀ i,S i → W}
    [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
    [∀ i,T2Space (P i)] [∀ i,ConnectedSpace (P i)]
    {HW HZ : Type*} [TopologicalSpace HW] [TopologicalSpace HZ]
    (J : ModelWithCorners ℝ (Euc 4) HW) [ChartedSpace HW W]
    (JZ : ModelWithCorners ℝ (Euc 4) HZ) [ChartedSpace HZ Z]
    [∀ i,ChartedSpace (Euc 4) (P i)] [∀ i,IsManifold (𝓡 4) ∞ (P i)]
    [∀ i,SecondCountableTopology (P i)] (p : ∀ i,P i)
    (seq : Sequence a k P B φ W g)
    (smooth : ∀ i, DiskSmooth (𝓡 4) ((B i).e ())) (r : ι) (v : S r)

include J JZ seq smooth in
theorem Sequence.presentation :
    ∃ (K : Subgroup (FundamentalGroup W (g r v)))
      (M : Decomposition W (g r v) Z (a r v) P p K),
      M.old.v.val = g r v ∧ M.old.access.toContinuousMap = ContinuousMap.const I (g r v) ∧
      M.fillOld.access.toContinuousMap = ContinuousMap.const I (a r v) ∧
      (∀ i y,∃ h : g i y ∈ M.old.U,M.fillOld.j ⟨g i y,h⟩ = a i y) := by
  let _ := chart_pathConnected (M:=Z) JZ
  let _ (i : Fin k) := chart_pathConnected (M:=P i) (𝓡 4)
  obtain ⟨A,F,⟨E⟩,kept⟩ := seq.star a r v
  let t (i) := (External.disk_extension (by decide) (𝓡 4) (B i)
    (fun _ => smooth i)).some
  obtain ⟨_,hv,eq⟩ := kept r v
  let x : A.remains := ⟨a r v,hv⟩
  have res (w : W) (e : F.base x = w) :
      ∃ (K : Subgroup (FundamentalGroup W w)) (M : Decomposition W w Z (a r v) P p K),
        M.old.v.val = w ∧ M.old.access.toContinuousMap = ContinuousMap.const I w ∧
        M.fillOld.access.toContinuousMap = ContinuousMap.const I (a r v) ∧
        (∀ i y,∃ h : g i y ∈ M.old.U,M.fillOld.j ⟨g i y,h⟩ = a i y) := by
    subst w
    obtain ⟨K,M,pt,ac,left,_⟩ := presentation_of_extensions J F E t x (a r v) p
    obtain ⟨hx,jx⟩ := left x
    have je : M.fillOld.j M.old.v = a r v := by
      rw [show M.old.v = ⟨F.base x,hx⟩ from Subtype.ext pt]
      exact jx
    let b : Path (a r v) (M.fillOld.j M.old.v) := (Path.refl (a r v)).cast rfl je
    let N := {M with fillOld := {M.fillOld with access := b}}
    refine ⟨K,N,pt,ac,rfl,?_⟩
    intro i y
    obtain ⟨_,h,ey⟩ := kept i y
    rw [← ey]
    exact left ⟨a i y,h⟩
  exact res _ eq

variable [ConnectedSpace W] (asph : HasContractibleCover Z)
include J JZ seq smooth asph in
theorem Sequence.proposition_6_2 :
    ∃ (K : Subgroup (FundamentalGroup W (g r v)))
      (M : Decomposition W (g r v) Z (a r v) P p K),
      M.old.v.val = g r v ∧ M.old.access.toContinuousMap = ContinuousMap.const I (g r v) ∧
      M.fillOld.access.toContinuousMap = ContinuousMap.const I (a r v) ∧
      (∀ i y,∃ h : g i y ∈ M.old.U,M.fillOld.j ⟨g i y,h⟩ = a i y) ∧
      (∃ e : Monoid.CoprodI (groups (a r v) p) ≃* FundamentalGroup W (g r v),
        ∀ i x, e (of (M:=groups (a r v) p) (i:=i) x) = M.into i x) ∧
      Nonempty ((piTwoRep W (g r v)).asModule ≃ₗ[ℤ[FundamentalGroup W (g r v)]]
        (action M.factor M.coefficient).asModule) ∧
      ∀ (T : Type*) [TopologicalSpace T] [ChartedSpace (Euc 2) T]
        [IsManifold (𝓡 2) ∞ T] [T2Space T] [SecondCountableTopology T]
        [CompactSpace T] [ConnectedSpace T], OrientedAtlas 2 T →
        ∀ (s : T) (n : ℕ), 1 ≤ n → HasSurfaceGenus s n →
        ∀ (ρ : FundamentalGroup T s →* FundamentalGroup Z (a r v)), Function.Injective ρ →
        H1Vanishing ((piTwoRep W (g r v)).comp (M.fillOld.into.comp ρ)) := by
  obtain ⟨K,M,pt,ac,bc,h⟩ := seq.presentation J JZ p smooth r v
  exact ⟨K,M,pt,ac,bc,h,proposition_6_2_presented M J asph⟩

end SurfaceConcordance.Sum.Glue.Six
