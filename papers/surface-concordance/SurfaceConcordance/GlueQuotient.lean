import SurfaceConcordance.GlueSum

/-! Apply the Section 6 computation directly to a quotient of the closed
exteriors, rather than assuming an open decomposition in the statement. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open scoped MonoidAlgebra
open Monoid.CoprodI
variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z]
    {HW HZ : Type*} [TopologicalSpace HW] [TopologicalSpace HZ]
    (J : ModelWithCorners ℝ (Euc 4) HW) [ChartedSpace HW W]
    {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    {A : Disks 4 (Fin k) Z} {B : ∀ i, Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim}

/-- The quotient map of the closed exteriors. The four fibre conditions are
exactly the identifications of the boundary spheres in the disjoint union. -/
structure IsGluing (φ : Fin k → Rim ≃ₜ Rim)
    (q : (A.remains ⊕ (Σ i, (B i).remains)) → W) : Prop where
  quotient : IsQuotientMap q
  left : ∀ x y, q (.inl x) = q (.inl y) → x = y
  right : ∀ i x y, q (.inr ⟨i,x⟩) = q (.inr ⟨i,y⟩) → x = y
  separate : ∀ i j, i ≠ j → ∀ x y, q (.inr ⟨i,x⟩) ≠ q (.inr ⟨j,y⟩)
  boundary : ∀ i x y, q (.inl x) = q (.inr ⟨i,y⟩) ↔
    ∃ t, A.face φ i t = x ∧ (B i).face plain () t = y

variable [T2Space W] [T2Space Z] [ConnectedSpace Z] [CompactSpace Z]
    [∀ i, T2Space (P i)] [∀ i, ConnectedSpace (P i)] [∀ i, CompactSpace (P i)]
    {q : (A.remains ⊕ (Σ i, (B i).remains)) → W} (hq : IsGluing (A:=A) (B:=B) φ q)

def IsGluing.closedSum (E : Extension A) (T : ∀ i, Extension (B i)) :
    ClosedSum W A B φ where
  base := fun x => q (.inl x)
  limb := fun i y => q (.inr ⟨i,y⟩)
  left := by
    let _ : CompactSpace A.remains := isCompact_iff_compactSpace.mp E.closed.isCompact
    exact (hq.quotient.continuous.comp continuous_inl).isClosedEmbedding (fun x y => hq.left x y)
  right := by
    intro i
    let _ : CompactSpace (B i).remains := isCompact_iff_compactSpace.mp (T i).closed.isCompact
    exact (hq.quotient.continuous.comp (continuous_inr.comp continuous_sigmaMk)).isClosedEmbedding
      (fun x y => hq.right i x y)
  disj := hq.separate
  seam := hq.boundary
  covers := by
    intro x
    obtain ⟨y,rfl⟩ := hq.quotient.surjective x
    rcases y with y|⟨i,y⟩
    · exact .inl ⟨y,rfl⟩
    exact .inr ⟨i,y,rfl⟩

variable (o : A.remains) (z : Z) (p : ∀ i, P i)
    (JZ : ModelWithCorners ℝ (Euc 4) HZ) [ChartedSpace HZ Z]
    [SecondCountableTopology Z] [IsManifold JZ ∞ Z]
    [∀ i, ChartedSpace (Euc 4) (P i)] [∀ i, IsManifold (𝓡 4) ∞ (P i)]
    [∀ i, SecondCountableTopology (P i)]
    (hA : ∀ i, DiskSmooth JZ (A.e i))
    (hB : ∀ i, DiskSmooth (𝓡 4) ((B i).e ()))

include J JZ hq hA hB in
theorem IsGluing.presentation :
    ∃ (Old : Subgroup (FundamentalGroup W (q (.inl o))))
      (M : Decomposition W (q (.inl o)) Z z P p Old),
      M.old.v.val = q (.inl o) ∧ M.old.access.toContinuousMap =
        ContinuousMap.const I (q (.inl o)) ∧
      (∀ x : A.remains, ∃ h : q (.inl x) ∈ M.old.U, M.fillOld.j ⟨q (.inl x),h⟩ = x.val) ∧
      (∀ i (y : (B i).remains), ∃ h : q (.inr ⟨i,y⟩) ∈ (M.side i).U,
        (M.fillSide i).j ⟨q (.inr ⟨i,y⟩),h⟩ = y.val) := by
  let _ := chart_pathConnected (M:=Z) JZ
  let _ (i : Fin k) := chart_pathConnected (M:=P i) (𝓡 4)
  obtain ⟨e⟩ := External.disk_extension (by decide) JZ A hA
  let t (i) := (External.disk_extension (by decide) (𝓡 4) (B i) (fun _ => hB i)).some
  exact presentation_of_extensions J (hq.closedSum e t) e t o z p

variable [ConnectedSpace W] (asph : HasContractibleCover Z)
include J JZ hq hA hB asph in
theorem proposition_6_2_glued :
    ∃ (Old : Subgroup (FundamentalGroup W (q (.inl o))))
      (M : Decomposition W (q (.inl o)) Z z P p Old),
      (∀ x : A.remains, ∃ h : q (.inl x) ∈ M.old.U, M.fillOld.j ⟨q (.inl x),h⟩ = x.val) ∧
      (∀ i (y : (B i).remains), ∃ h : q (.inr ⟨i,y⟩) ∈ (M.side i).U,
        (M.fillSide i).j ⟨q (.inr ⟨i,y⟩),h⟩ = y.val) ∧
      (∃ e : Monoid.CoprodI (groups z p) ≃* FundamentalGroup W (q (.inl o)),
        ∀ i g, e (of (M:=groups z p) (i:=i) g) = M.into i g) ∧
      Nonempty ((piTwoRep W (q (.inl o))).asModule ≃ₗ[ℤ[FundamentalGroup W (q (.inl o))]]
        (action M.factor M.coefficient).asModule) ∧
      ∀ (S : Type*) [TopologicalSpace S] [ChartedSpace (Euc 2) S]
        [IsManifold (𝓡 2) ∞ S] [T2Space S] [SecondCountableTopology S]
        [CompactSpace S] [ConnectedSpace S], OrientedAtlas 2 S →
        ∀ (s : S) (g : ℕ), 1 ≤ g → HasSurfaceGenus s g →
        ∀ (ρ : FundamentalGroup S s →* FundamentalGroup Z z), Function.Injective ρ →
        H1Vanishing ((piTwoRep W (q (.inl o))).comp (M.fillOld.into.comp ρ)) := by
  obtain ⟨K,M,-,-,left,right⟩ := hq.presentation J o z p JZ hA hB
  exact ⟨K,M,left,right,proposition_6_2_presented M J asph⟩

end SurfaceConcordance.Sum.Glue
