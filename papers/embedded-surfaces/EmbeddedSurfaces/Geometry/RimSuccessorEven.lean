import EmbeddedSurfaces.Geometry.RimIteratedPages
import EmbeddedSurfaces.Geometry.RimSuccessorCharacter
import EmbeddedSurfaces.Geometry.RimSuccessorSource
import EmbeddedSurfaces.Geometry.SeedEvenCore
import EmbeddedSurfaces.Geometry.RimVerticalMeridianSeed
import EmbeddedSurfaces.Geometry.RimSourceSlope
import EmbeddedSurfaces.Geometry.SeedEvenPeripheral

/-! First vertical faithfulness using an identification of oriented based
curves in the original parameter surface. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 500000
namespace EmbeddedSurfaces.Geometry.Seed.EvenVertical
open ProductMarking PageBoundary PageCover Horizontal Rim Rim.NormalUpdate Rim.RoofStep RimIncidence
attribute [local irreducible] ProductMarking.actual Horizontal.base DiskWhiskers.base
variable (r : ℕ) (hr : 0<r) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
variable (arcs : Fin (2*r) → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
variable (marks : ∀ i, Loops _ (FramedTube.endCircle (ss i) 1) →* Zc)
variable (pos : ∀ i, marks i (meridian (FramedTube.endCircle (ss i)) 1) = .ofAdd 1)
variable (inf : ∀ i, orderOf (LongitudeSubgroups.localLongitude arcs ss ts marks i) = 0)
variable (o : Orientation 2 (surface (2*r))) (v : Orientation 4 (StandardSphere 4))
local notation "n₀" => 2*r
local notation "up" => Horizontal.upper n₀
local notation "low" => Horizontal.lower n₀
local notation "point" => up (south n₀)
local notation "q₀" => Horizontal.base p L arcs ss
local notation "down" => Path.Homotopic.Quotient.mk (Horizontal.lambda n₀)
local notation "pre" => DiskHistory.preliminary p L arcs

local notation "boundarySubgroup" => (peripheral (evenRegions r hr) ()).range

include hr pos inf o v in
/-- Choose the old tubular section by Proposition 4.2. Any aligned first
vertical surgery with the indicated oriented meridian, perimeter slope and
one-crossing access data then has a faithful genuine normal section. -/
theorem first_vertical_normalized :
    ∃ (D : ProductTube pre) (χ : Loops (OpenComplement pre) ((D.unitSection (ContinuousMap.const _ 1)) point) →* Zc),
      ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart ∧
      ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target ∧
      χ (Boundary.meridian D.boundary point)=.ofAdd 1 ∧
      (∃ path : Path (DiskWhiskers.base p L arcs ss) ((D.unitSection (ContinuousMap.const _ 1)) point),
        ∀ i, χ ((rebase path).symm (SurfaceFactor.signedMeridian p L arcs ss i)) = .ofAdd 1) ∧
      ∀ (c : Coordinates (preliminarySurface r p L arcs o v)) (k : LongArc) (s : Cutoff k) (T : FramedTube s)
        (h : Aligned c s D) (θ : Circle) (a : Path point (entry c s θ))
        (b : Path (exitPoint c s θ) (low (south n₀))),
        (∀ x, up x ∈ access c s) → (∀ x, low x ∈ access c s) →
        (∀ t, a t ∈ access c s) → (∀ t, b t ∈ access c s) →
        Path.Homotopic (Horizontal.lambda n₀) (route c s θ a b) →
        sourceSlope c s θ a = onLoops up (south n₀) (SeamLongitudes.main (2*r) (by omega)) →
          ∀ (χK : Loops _ (s.normalCircle 1) →* Zc),
            χK (meridian s.normalCircle 1) = .ofAdd 1 →
            χK (BasedDiskGroup.toCenter s (T.constantLongitude 1)) = 1 →
            orderOf (BasedDiskGroup.toCenter s (T.constantLongitude 1)) = 0 →
            let B := nextTube c s D T h
            let push := onLoops (B.unitSection (ContinuousMap.const _ 1)) point
            Injective push ∧ SuccessorCharacter.Normalized (Boundary.meridian B.boundary point) push
              ((∀ i, IsCyclic (Group.Abelianization (Loops _ (FramedTube.endCircle (ss i) 1)))) ∧
               IsCyclic (Group.Abelianization (Loops _ (s.normalCircle 1)))) := by
  obtain ⟨D,χ,fwd,rev,fiber,signed,same,faithful,null,_⟩ :=
    VerticalInitial.smooth_initial_pages_oriented n₀ (by omega) p L arcs ss ts marks pos inf o v
  refine ⟨D,χ,fwd,rev,fiber,signed,?_⟩
  intro c k s T h θ a b hu hv ha hb across core χK kp kz ki
  let e := oldMark c s D h θ a
  let initial := former r p L arcs o v c s D h θ a
  let U := initial.comp (onLoops up (south n₀))
  let V := initial.comp (mapBasedLoops low down)
  have eqV : V = U := congrArg (fun j => e.symm.toMonoidHom.comp j) same
  have hu' : Injective U := e.symm.injective.comp faithful
  have hz (x) : (χ.comp e.toMonoidHom) (U x) = 1 :=
    (congrArg χ (e.apply_symm_apply _)).trans (null x)
  let γ := evenBoundaryIso r hr
  have sl : Cutoff.oldSlope c s = U (γ (.ofAdd 1) : Loops (Page n₀) (south n₀)) := by
    apply e.injective
    rw [show e (U (γ (.ofAdd 1))) = ((onLoops (D.unitSection (ContinuousMap.const _ 1)) point).comp (onLoops up (south n₀))) (γ (.ofAdd 1)) from e.apply_symm_apply _,even_generator]
    exact (pushes_slope c s D h θ a).trans (congrArg (onLoops (D.unitSection (ContinuousMap.const _ 1)) point) core)
  have positive : χ (e (Cutoff.oldMeridian c s))=.ofAdd 1 :=
    (congrArg χ (Rim.VerticalMeridian.oldMark_meridian c s D h θ a)).trans fiber
  have inj := section_injective r hr p L arcs o v c s D T h θ a hu hv b ha hb across γ
    (χ.comp e.toMonoidHom) χK eqV hu' hz positive sl kp kz ki
  let H := nextHomotopy c s D T h
  let β := Path.Homotopic.Quotient.mk (H.evalAt point)
  have eqn (z : Loops (surface n₀) point) :
      onLoops (sectionMap c s D T h) point z = mapBasedLoops _ β z := by
    have he := Based.homotopy H point β z
    rw [Path.Homotopic.Quotient.trans_symm] at he
    exact (Based.based_refl _ point z).symm.trans he
  constructor
  · intro x y he
    exact inj ((eqn x).trans ((congrArg (rebase (H.evalAt point)) he).trans (eqn y).symm))
  · let B := nextTube c s D T h
    let E := normalMark c s D T h θ a (hu (south n₀))
    let μ := Boundary.meridian B.boundary point
    let push := onLoops (B.unitSection (ContinuousMap.const _ 1)) point
    let X := χ.comp e.toMonoidHom
    have hn : X (Cutoff.oldSlope c s)=1 := (congrArg X sl).trans (hz _)
    obtain ⟨ψ,leftEq,rightEq,cyclic⟩ := SuccessorCharacter.extend_character c s X χK positive hn kp
    let η := ψ.comp E.toMonoidHom
    have pos' : η μ=.ofAdd 1 := (VerticalMeridian.successor_fiber c s D T h θ a (hu (south n₀)) ψ).trans ((rightEq _).trans kp)
    apply SuccessorCharacter.normalized_of η pos'
    · apply even_null r hr
      · intro z
        have eqn := (marked_pages c s D T h up low (south n₀) θ a b hu hv ha hb z).1
        exact (congrArg ψ eqn).trans ((leftEq _).trans (hz z))
      · intro z
        have eqn := (marked_pages c s D T h up low (south n₀) θ a b hu hv ha hb z).2
        have path : down = .mk (route c s θ a b) := Quotient.sound across
        rw [←path] at eqn
        have val : X (V z)=1 := (congrArg X (DFunLike.congr_fun eqV z)).trans (hz z)
        exact (congrArg ψ eqn).trans ((SuccessorCharacter.on_conj ψ _ _).trans ((leftEq _).trans val))
    · rintro ⟨localGroups,knotGroup⟩
      let roof := signed.choose
      have h₀ := SuccessorCharacter.preliminary_cyclic (by omega : 0<n₀) p L arcs ss o v marks pos localGroups
      have ho := SuccessorCharacter.cyclic_transport ((rebase roof).symm.trans e.symm) h₀
      exact SuccessorCharacter.cyclic_transport E.symm (cyclic ho knotGroup)

end EmbeddedSurfaces.Geometry.Seed.EvenVertical
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenVertical.first_vertical_normalized
