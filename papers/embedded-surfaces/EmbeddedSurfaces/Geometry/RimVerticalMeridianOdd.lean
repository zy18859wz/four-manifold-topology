import EmbeddedSurfaces.Geometry.SeedOddSignedCore
import EmbeddedSurfaces.Geometry.RimVerticalMeridianPropagation

/-! The physical odd seed push-off with the second meridian evaluated
through the actual first replacement. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace EmbeddedSurfaces.Geometry.Seed.OddVertical
open ProductMarking PageBoundary PageCover Amalgam Rim Rim.NormalUpdate Rim.Cutoff Rim.RoofStep RimIncidence
attribute [local irreducible] ProductMarking.actual DiskWhiskers.base
variable (r : ℕ) (p : StandardSphere 4) (A : Euclid 4 ≃L[ℝ] Puncture.Four) (arcs : Fin (2*r+1) → LongArc)
variable (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
variable (marks : ∀ i, Loops _ (FramedTube.endCircle (ss i) 1) →* Zc)
variable (pos : ∀ i, marks i (meridian (FramedTube.endCircle (ss i)) 1) = .ofAdd 1)
variable (inf : ∀ i, orderOf (LongitudeSubgroups.localLongitude arcs ss ts marks i) = 0)
variable (o : Orientation 2 (surface (2*r+1))) (v : Orientation 4 (StandardSphere 4))
local notation "g₀" => 2*r+1
local notation "x₀" => south g₀
local notation "up" => Horizontal.upper g₀
local notation "lo" => Horizontal.lower g₀
local notation "q₀" => up x₀
local notation "C₀" => (peripheral (oddRegions r) false).range
local notation "W₀" => (peripheral (oddRegions r) true).range
local notation "bridge" => oddBridge r (.refl q₀)
local notation "pre" => DiskHistory.preliminary p A arcs
local notation "λ₀" => Path.Homotopic.Quotient.mk (Horizontal.lambda g₀)

include pos inf o v in
theorem two_vertical_propagated :
    ∃ (D : ProductTube pre) (χ : Loops (OpenComplement pre) ((D.unitSection (ContinuousMap.const _ 1)) q₀) →* Zc),
      ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart ∧
      ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target ∧
      (∃ b : Path (DiskWhiskers.base p A arcs ss) ((D.unitSection (ContinuousMap.const _ 1)) q₀),
        ∀ i, χ ((rebase b).symm (SurfaceFactor.signedMeridian p A arcs ss i))=.ofAdd 1) ∧
      ∀ (c : Coordinates (preliminarySurface r p A arcs o v)) (k : LongArc) (s : Cutoff k)
        (T : FramedTube s) (h : Aligned c s D) (θ : Circle) (a : Path q₀ (entry c s θ))
        (b : Path (exitPoint c s θ) (lo x₀)) (hu : ∀ y, up y ∈ access c s),
        (∀ y, lo y ∈ access c s) → (∀ t, a t ∈ access c s) → (∀ t, b t ∈ access c s) →
        ∀ (c₂ : Coordinates (c.replacement k)) (k₂ : LongArc) (s₂ : Cutoff k₂)
          (T₂ : FramedTube s₂) (h₂ : Aligned c₂ s₂ (nextTube c s D T h)) (φ : Circle)
          (a₂ : Path q₀ (entry (F:=c.replacement k) c₂ s₂ φ)) (b₂ : Path (exitPoint (F:=c.replacement k) c₂ s₂ φ) (lo x₀)),
          (∀ y, up y ∈ access (F:=c.replacement k) c₂ s₂) → (∀ y, lo y ∈ access (F:=c.replacement k) c₂ s₂) →
          (∀ t, a₂ t ∈ access (F:=c.replacement k) c₂ s₂) → (∀ t, b₂ t ∈ access (F:=c.replacement k) c₂ s₂) →
          (∀ t, (route (F:=c.replacement k) c₂ s₂ φ a₂ b₂) t ∈ access c s) →
          (∀ t, (route c s θ a b) t ∈ access (F:=c.replacement k) c₂ s₂) →
          λ₀=.mk (route c s θ a b) →
          bridge=toLoop ((.mk (route (F:=c.replacement k) c₂ s₂ φ a₂ b₂) : Arrow q₀ (lo x₀)) ▷ (.mk (route c s θ a b) : Arrow q₀ (lo x₀)).symm) →
          sourceSlope c s θ a=onLoops up x₀ (SeamLongitudes.main g₀ (by omega))⁻¹ →
          sourceSlope c₂ s₂ φ a₂=onLoops up x₀ (MulAut.conj (OddPeripheralMarks.correctionLoop r) (SeamLongitudes.exceptional r)) →
          let X := χ.comp (oldMark c s D h θ a).toMonoidHom
          X (oldMeridian c s)=.ofAdd 1 →
          ∀ (χK : Loops _ (s.normalCircle 1) →* Zc) (χT : Loops _ (s₂.normalCircle 1) →* Zc),
          χK (meridian s.normalCircle 1)=.ofAdd 1 → χT (meridian s₂.normalCircle 1)=.ofAdd 1 →
          χK (BasedDiskGroup.toCenter s (T.constantLongitude 1))=1 → orderOf (BasedDiskGroup.toCenter s (T.constantLongitude 1))=0 →
          χT (BasedDiskGroup.toCenter s₂ (T₂.constantLongitude 1))=1 → orderOf (BasedDiskGroup.toCenter s₂ (T₂.constantLongitude 1))=0 →
          Injective (onLoops ((nextTube c₂ s₂ (nextTube c s D T h) T₂ h₂).unitSection (ContinuousMap.const _ 1)) q₀) := by
  obtain ⟨D,χ,smooth,inv,signed,step⟩ := two_vertical_signed r p A arcs ss ts marks pos inf o v
  refine ⟨D,χ,smooth,inv,signed,?_⟩
  intro c k s T h θ a b hu hv ha hb c₂ k₂ s₂ T₂ h₂ φ a₂ b₂ hu₂ hv₂ ha₂ hb₂ miss₁ miss₂ preferred circuit core core₂ X₁ mu χK χT pk pt z₁ i₁ z₂ i₂
  exact step c k s T h θ a b hu hv ha hb c₂ k₂ s₂ T₂ h₂ φ a₂ b₂ hu₂ hv₂ ha₂ hb₂
    miss₁ miss₂ preferred circuit core core₂ mu χK χT pk pt z₁ i₁ z₂ i₂
    (fun ψ _ rightEq => Rim.VerticalMeridian.second_positive c s D T h θ a (hu x₀)
      c₂ s₂ h₂ φ a₂ χK pk ψ rightEq)
include pos inf o v in
theorem two_vertical_calibrated :
    ∃ (D : ProductTube pre) (χ : Loops (OpenComplement pre) ((D.unitSection (ContinuousMap.const _ 1)) q₀) →* Zc),
      ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart ∧
      ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target ∧
      χ (Boundary.meridian D.boundary q₀)=.ofAdd 1 ∧
      (∃ b : Path (DiskWhiskers.base p A arcs ss) ((D.unitSection (ContinuousMap.const _ 1)) q₀),
        ∀ i, χ ((rebase b).symm (SurfaceFactor.signedMeridian p A arcs ss i))=.ofAdd 1) ∧
      ∀ (c : Coordinates (preliminarySurface r p A arcs o v)) (k : LongArc) (s : Cutoff k)
        (T : FramedTube s) (h : Aligned c s D) (θ : Circle) (a : Path q₀ (entry c s θ))
        (b : Path (exitPoint c s θ) (lo x₀)) (hu : ∀ y, up y ∈ access c s),
        (∀ y, lo y ∈ access c s) → (∀ t, a t ∈ access c s) → (∀ t, b t ∈ access c s) →
        ∀ (c₂ : Coordinates (c.replacement k)) (k₂ : LongArc) (s₂ : Cutoff k₂)
          (T₂ : FramedTube s₂) (h₂ : Aligned c₂ s₂ (nextTube c s D T h)) (φ : Circle)
          (a₂ : Path q₀ (entry (F:=c.replacement k) c₂ s₂ φ)) (b₂ : Path (exitPoint (F:=c.replacement k) c₂ s₂ φ) (lo x₀)),
          (∀ y, up y ∈ access (F:=c.replacement k) c₂ s₂) → (∀ y, lo y ∈ access (F:=c.replacement k) c₂ s₂) →
          (∀ t, a₂ t ∈ access (F:=c.replacement k) c₂ s₂) → (∀ t, b₂ t ∈ access (F:=c.replacement k) c₂ s₂) →
          (∀ t, (route (F:=c.replacement k) c₂ s₂ φ a₂ b₂) t ∈ access c s) →
          (∀ t, (route c s θ a b) t ∈ access (F:=c.replacement k) c₂ s₂) →
          λ₀=.mk (route c s θ a b) →
          bridge=toLoop ((.mk (route (F:=c.replacement k) c₂ s₂ φ a₂ b₂) : Arrow q₀ (lo x₀)) ▷ (.mk (route c s θ a b) : Arrow q₀ (lo x₀)).symm) →
          sourceSlope c s θ a=onLoops up x₀ (SeamLongitudes.main g₀ (by omega))⁻¹ →
          sourceSlope c₂ s₂ φ a₂=onLoops up x₀ (MulAut.conj (OddPeripheralMarks.correctionLoop r) (SeamLongitudes.exceptional r)) →
          ∀ (χK : Loops _ (s.normalCircle 1) →* Zc) (χT : Loops _ (s₂.normalCircle 1) →* Zc),
          χK (meridian s.normalCircle 1)=.ofAdd 1 → χT (meridian s₂.normalCircle 1)=.ofAdd 1 →
          χK (BasedDiskGroup.toCenter s (T.constantLongitude 1))=1 → orderOf (BasedDiskGroup.toCenter s (T.constantLongitude 1))=0 →
          χT (BasedDiskGroup.toCenter s₂ (T₂.constantLongitude 1))=1 → orderOf (BasedDiskGroup.toCenter s₂ (T₂.constantLongitude 1))=0 →
          Injective (onLoops ((nextTube c₂ s₂ (nextTube c s D T h) T₂ h₂).unitSection (ContinuousMap.const _ 1)) q₀) := by
  obtain ⟨D,χ,fwd,rev,fiber,signed,same,faithful,null,solid⟩ :=
    VerticalInitial.smooth_initial_pages_oriented g₀ (by omega) p A arcs ss ts marks pos inf o v
  refine ⟨D,χ,fwd,rev,fiber,signed,?_⟩
  intro c k s T h θ a b hu hv ha hb c₂ k₂ s₂ T₂ h₂ φ a₂ b₂ hu₂ hv₂ ha₂ hb₂ miss₁ miss₂ preferred circuit core core₂ χK χT pk pt z₁ i₁ z₂ i₂
  let ref := oldMark c s D h θ a
  let X₁ := χ.comp ref.toMonoidHom
  let M : Alexander.Marking _ := ⟨χK,meridian s.normalCircle 1,pk⟩
  let N : Alexander.Marking _ := ⟨χT,meridian s₂.normalCircle 1,pt⟩
  have positive : X₁ (oldMeridian c s)=.ofAdd 1 :=
    (congrArg χ (Rim.VerticalMeridian.oldMark_meridian c s D h θ a)).trans fiber
  apply normal_injective r p A arcs o v c s D T h θ a b hu hv ha hb c₂ s₂ T₂ h₂ φ a₂ b₂ hu₂ hv₂ ha₂ hb₂ miss₁ miss₂
    X₁ M N (OddPeripheralMarks.mainIso r) (OddPeripheralMarks.otherIso r)
    preferred circuit (solid _ (OddBridgeSolid.solid r (.refl q₀))) _ _ _ _ _ positive rfl rfl z₁ i₁ z₂ i₂
    (fun ψ _ hright => Rim.VerticalMeridian.second_positive c s D T h θ a (hu x₀) c₂ s₂ h₂ φ a₂ χK pk ψ hright)
  · intro z
    exact congrArg ref.symm (DFunLike.congr_fun same z)
  · exact ref.symm.injective.comp faithful
  · intro z
    exact (congrArg χ (ref.apply_symm_apply _)).trans (null z)
  · simpa only [OddPeripheralMarks.main_generator] using core
  · simpa only [OddPeripheralMarks.other_generator] using core₂

end EmbeddedSurfaces.Geometry.Seed.OddVertical
#print axioms EmbeddedSurfaces.Geometry.Seed.OddVertical.two_vertical_propagated

#print axioms EmbeddedSurfaces.Geometry.Seed.OddVertical.two_vertical_calibrated
