import EmbeddedSurfaces.Geometry.RimSuccessorOdd
import OrientedOddAnnuli
import EmbeddedSurfaces.Geometry.RimVerticalMeridianOdd
import OrientedOddVertical
import EmbeddedSurfaces.Geometry.RimBlockFromTube
import EmbeddedSurfaces.Geometry.RimTwoBridges

/-! Choose the ambient chart of each odd vertical replacement from its
intrinsic smooth annulus and the actual normal tube at that stage. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace EmbeddedSurfaces.Geometry.Seed.OrientedOddAnnuli
open OddVertical
open ProductMarking PageBoundary PageCover Amalgam Rim Rim.NormalUpdate Rim.Cutoff Rim.RoofStep RimIncidence
attribute [local irreducible] ProductMarking.actual DiskWhiskers.base
variable (r : ℕ) (p : StandardSphere 4) (A : Euclid 4 ≃L[ℝ] Puncture.Four) (arcs : Fin (2*r+1) → LongArc)
variable (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
variable (marks : ∀ i, Loops _ (FramedTube.endCircle (ss i) 1) →* Zc)
variable (pos : ∀ i, marks i (meridian (FramedTube.endCircle (ss i)) 1) = .ofAdd 1)
variable (inf : ∀ i, orderOf (LongitudeSubgroups.localLongitude arcs ss ts marks i) = 0)
local notation "sourceOrientation" => integralOrientation (2*r+1) (by omega)
local notation "g₀" => 2*r+1
local notation "x₀" => south g₀
local notation "up" => Horizontal.upper g₀
local notation "lo" => Horizontal.lower g₀
local notation "q₀" => up x₀
local notation "pre" => DiskHistory.preliminary p A arcs
local notation "F₀" => preliminarySurface r p A arcs sourceOrientation fourSphereOrientation
local notation "λ₀" => Path.Homotopic.Quotient.mk (Horizontal.lambda g₀)

include pos inf in
theorem injective_from_annuli_normalized :
    ∃ (D : ProductTube pre) (χ : Loops (OpenComplement pre) ((D.unitSection (ContinuousMap.const _ 1)) q₀) →* Zc),
      ∃ (forward : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart)
        (backward : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target),
      χ (Boundary.meridian D.boundary q₀)=.ofAdd 1 ∧
      (∃ b : Path (DiskWhiskers.base p A arcs ss) ((D.unitSection (ContinuousMap.const _ 1)) q₀),
        ∀ i, χ ((rebase b).symm (SurfaceFactor.signedMeridian p A arcs ss i))=.ofAdd 1) ∧
      ∀ (A₁ : PartialDiffeomorph (𝓡 2) annulusModel (surface g₀) Annulus ∞) (onto₁ : A₁.target=univ)
        (k : LongArc) (s : Cutoff k) (T : FramedTube s),
        let c := TubeBlock.coordinates (F:=F₀) A₁ onto₁ D forward backward s
        let h := TubeBlock.aligned (F:=F₀) A₁ onto₁ D forward backward s
        ∀ (θ : Circle) (a : Path q₀ (entry c s θ))
        (b : Path (exitPoint c s θ) (lo x₀)) (hu : ∀ y, up y ∈ access c s),
        (∀ y, lo y ∈ access c s) → (∀ t, a t ∈ access c s) → (∀ t, b t ∈ access c s) →
        ∀ (A₂ : PartialDiffeomorph (𝓡 2) annulusModel (surface g₀) Annulus ∞) (onto₂ : A₂.target=univ)
          (k₂ : LongArc) (s₂ : Cutoff k₂) (T₂ : FramedTube s₂),
          let D₁ := nextTube c s D T h
          let regular₁ := nextTube_smooth c s D T h forward backward
          let c₂ := TubeBlock.coordinates (F:=c.replacement k) A₂ onto₂ D₁ regular₁.1 regular₁.2 s₂
          let h₂ := TubeBlock.aligned (F:=c.replacement k) A₂ onto₂ D₁ regular₁.1 regular₁.2 s₂
          ∀ (φ : Circle)
          (a₂ : Path q₀ (entry (F:=c.replacement k) c₂ s₂ φ)) (b₂ : Path (exitPoint (F:=c.replacement k) c₂ s₂ φ) (lo x₀)),
          (∀ y, up y ∈ access (F:=c.replacement k) c₂ s₂) → (∀ y, lo y ∈ access (F:=c.replacement k) c₂ s₂) →
          (∀ t, a₂ t ∈ access (F:=c.replacement k) c₂ s₂) → (∀ t, b₂ t ∈ access (F:=c.replacement k) c₂ s₂) →
          (∀ t, (route (F:=c.replacement k) c₂ s₂ φ a₂ b₂) t ∈ access c s) →
          (∀ t, (route c s θ a b) t ∈ access (F:=c.replacement k) c₂ s₂) →
          λ₀=.mk (route c s θ a b) →
          Path.Homotopic.Quotient.mk (OddMarkedRoute.route r)=.mk (route (F:=c.replacement k) c₂ s₂ φ a₂ b₂) →
          sourceSlope c s θ a=onLoops up x₀ (SeamLongitudes.main g₀ (by omega))⁻¹ →
          sourceSlope c₂ s₂ φ a₂=onLoops up x₀ (MulAut.conj (OddPeripheralMarks.correctionLoop r) (SeamLongitudes.exceptional r)) →
          ∀ (χK : Loops _ (s.normalCircle 1) →* Zc) (χT : Loops _ (s₂.normalCircle 1) →* Zc),
          χK (meridian s.normalCircle 1)=.ofAdd 1 → χT (meridian s₂.normalCircle 1)=.ofAdd 1 →
          χK (BasedDiskGroup.toCenter s (T.constantLongitude 1))=1 → orderOf (BasedDiskGroup.toCenter s (T.constantLongitude 1))=0 →
          χT (BasedDiskGroup.toCenter s₂ (T₂.constantLongitude 1))=1 → orderOf (BasedDiskGroup.toCenter s₂ (T₂.constantLongitude 1))=0 →
          let D₂ := nextTube c₂ s₂ D₁ T₂ h₂
          ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D₂.chart ∧
          ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D₂.chart.symm D₂.chart.target ∧
          Injective (onLoops (D₂.unitSection (ContinuousMap.const _ 1)) q₀) ∧
            SuccessorCharacter.Normalized (Boundary.meridian D₂.boundary q₀) (onLoops (D₂.unitSection (ContinuousMap.const _ 1)) q₀)
              ((∀ i, IsCyclic (Group.Abelianization (Loops _ (FramedTube.endCircle (ss i) 1)))) ∧
               IsCyclic (Group.Abelianization (Loops _ (s.normalCircle 1))) ∧
               IsCyclic (Group.Abelianization (Loops _ (s₂.normalCircle 1)))) := by
  obtain ⟨D,χ,forward,backward,fiber,signed,applyStages⟩ :=
    two_vertical_normalized r p A arcs ss ts marks pos inf sourceOrientation fourSphereOrientation
  refine ⟨D,χ,forward,backward,fiber,signed,?_⟩
  intro A₁ onto₁ k s T c h θ a b hu hv ha hb A₂ onto₂ k₂ s₂ T₂ D₁ regular₁ c₂ h₂ φ a₂ b₂
    hu₂ hv₂ ha₂ hb₂ miss₁ miss₂ preferred exceptional core₁ core₂ χK χT pk pt z₁ i₁ z₂ i₂ D₂
  have regular₂ := nextTube_smooth c₂ s₂ D₁ T₂ h₂ regular₁.1 regular₁.2
  exact ⟨regular₂.1,regular₂.2,applyStages c k s T h θ a b hu hv ha hb c₂ k₂ s₂ T₂ h₂ φ a₂ b₂ hu₂ hv₂ ha₂ hb₂
    miss₁ miss₂ preferred (by rw [OddMarkedRoute.letter,exceptional,preferred]) core₁ core₂ χK χT pk pt z₁ i₁ z₂ i₂⟩

end EmbeddedSurfaces.Geometry.Seed.OrientedOddAnnuli
#print axioms EmbeddedSurfaces.Geometry.Seed.OrientedOddAnnuli.injective_from_annuli_normalized
