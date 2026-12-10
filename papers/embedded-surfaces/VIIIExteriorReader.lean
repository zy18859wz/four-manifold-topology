import VIIIPrincipal
import CompactExteriorAlexander

/-! Separate reader test on both geometric heads. It retains one prescribed
knot cover and all pairwise and memberwise properties in the same sequence,
then reads the positively marked homology on any selected tubular exteriors. -/
noncomputable section
open Function Topology Manifold
open scoped Manifold ContDiff
namespace EmbeddedSurfaces.Geometry.PhaseVIII.ExteriorReader
open KnotChoice KnotChoice.SeifertGeometry KnotChoice.Kleinian
local notation "Λ" => LaurentPolynomial ℤ

def family (g : ℕ) (X : ClosedOriented 4) (K : ClassicalKnot) : Prop :=
  ∃ (Q : MeridianCover K.val (round 0) (round 2)) (F : ℕ→SurfaceIn X),
    (∀ i j,i≠j → ¬ TopologicallyEquivalent (F i) (F j)) ∧
    ∀ i, IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (F i).parametrization ∧
      HasGenus (F i).surface g ∧ topExtendable (F i)=⊥ ∧ smoothExtendable (F i)=⊥ ∧
      ∃ P : MeridianCover (F i).parametrization (F i).surface.orientation X.orientation,
        Nonempty (P.AlexanderModule≃ₗ[Λ]Q.AlexanderModule) ∧
        ∀ (U : ProductTube (F i).parametrization) (V : ProductTube K.val),
        IsCoveringMap (CompactExteriorAlexander.projection U P) ∧
        IsCoveringMap (CompactExteriorAlexander.projection V Q) ∧
        CompactExteriorAlexander.retract U P (P.lift 1) =
          (CompactExteriorAlexander.generator U P).val (CompactExteriorAlexander.retract U P (P.lift 0)) ∧
        CompactExteriorAlexander.retract V Q (Q.lift 1) =
          (CompactExteriorAlexander.generator V Q).val (CompactExteriorAlexander.retract V Q (Q.lift 0)) ∧
        Nonempty (CompactExteriorAlexander.AlexanderModule U P ≃ₗ[Λ] CompactExteriorAlexander.AlexanderModule V Q)

private theorem compact_exteriors {g X K} (conclusion : FamilyConclusion g X K) : family g X K := by
  obtain ⟨o₁,o₃,pos₁,pos₃,Q,F,sep,rows⟩:=conclusion
  obtain rfl:=round_unique pos₁
  obtain rfl:=round_unique pos₃
  refine ⟨Q,F,sep,?_⟩
  intro i
  obtain ⟨genus,top,smooth,P,⟨φ⟩⟩:=rows i
  refine ⟨(F i).embedded,genus,top,smooth,P,⟨φ⟩,?_⟩
  intro U V
  exact ⟨CompactExteriorAlexander.covering U P,CompactExteriorAlexander.covering V Q,
    (CompactExteriorAlexander.positive_lift U P).2,(CompactExteriorAlexander.positive_lift V Q).2,
    ⟨(CompactExteriorAlexander.comparison U P).trans (φ.trans (CompactExteriorAlexander.comparison V Q).symm)⟩⟩

variable (mapping : ∀ g hg,MappingTheorems g hg)
    (cuts : ∀ g (hg : 3≤g),SurfaceBanks.Unparametrized (parameter g hg))
    (extendBanks : SurfaceBanks.BoundaryExtension) (strips : SurfaceSlit.LocalRectangles)
    (slits : SurfaceSlit.UnmarkedSlits) (extendSlits : SurfaceSlit.SlitExtension)
    (orient : FundamentalClassTheorem) (disks : PalaisArc.Disks)
    (pages : Surfaces) (bank : BankPresentation) (skew : SkewUnimodular)
    (sharp : Friedl) (fresh : Kalfagianni) (domain : InvarianceOfDomain) (cusps : CuspEnds)
    (mostow : Mostow) (finiteGeneration : LatticeGeneration) (rank : SubgroupRank)
    (linear : LinearHolonomy) (free : SchottkyDomains)

include mapping cuts extendBanks strips slits extendSlits orient disks pages bank skew sharp fresh domain cusps mostow finiteGeneration rank linear free in
theorem sphere (g : ℕ) (hg : 3≤g) (K : ClassicalKnot) :
    family g (roundSphere 4 (by decide) (round 3)) K := by
  obtain ⟨o₄,pos,h⟩:=PhaseVIII.theorem_1_1 mapping cuts extendBanks strips slits extendSlits orient disks pages bank skew
    sharp fresh domain cusps mostow finiteGeneration rank linear free g hg K
  obtain rfl:=round_unique pos
  exact compact_exteriors h

include mapping cuts extendBanks strips slits extendSlits orient disks pages bank skew sharp fresh domain cusps mostow finiteGeneration rank linear free in
theorem ambient (X : ClosedOriented 4) (simple : SimplyConnectedSpace X.carrier) (g : ℕ) (hg : 3≤g) (K : ClassicalKnot) :
    family g X K :=
  compact_exteriors (PhaseVIII.corollary_1_2 mapping cuts extendBanks strips slits extendSlits orient disks pages bank skew sharp fresh
    domain cusps mostow finiteGeneration rank linear free X simple g hg K)

end EmbeddedSurfaces.Geometry.PhaseVIII.ExteriorReader
#print axioms EmbeddedSurfaces.Geometry.PhaseVIII.ExteriorReader.sphere
#print axioms EmbeddedSurfaces.Geometry.PhaseVIII.ExteriorReader.ambient
