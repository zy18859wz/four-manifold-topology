import EmbeddedSurfaces.Geometry.RimSuccessorCharacter
import EmbeddedSurfaces.Geometry.RimSuccessorSource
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
theorem two_vertical_normalized :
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
          let B := nextTube c₂ s₂ (nextTube c s D T h) T₂ h₂
            let push := onLoops (B.unitSection (ContinuousMap.const _ 1)) q₀
            Injective push ∧ SuccessorCharacter.Normalized (Boundary.meridian B.boundary q₀) push
              ((∀ i, IsCyclic (Group.Abelianization (Loops _ (FramedTube.endCircle (ss i) 1)))) ∧
               IsCyclic (Group.Abelianization (Loops _ (s.normalCircle 1))) ∧
               IsCyclic (Group.Abelianization (Loops _ (s₂.normalCircle 1)))) := by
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
  constructor
  · apply normal_injective r p A arcs o v c s D T h θ a b hu hv ha hb c₂ s₂ T₂ h₂ φ a₂ b₂ hu₂ hv₂ ha₂ hb₂ miss₁ miss₂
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
  · let B₁ := nextTube c s D T h
    let B₂ := nextTube c₂ s₂ B₁ T₂ h₂
    let e₁ := normalMark c s D T h θ a (hu x₀)
    let e₂ := normalMark c₂ s₂ B₁ T₂ h₂ φ a₂ (hu₂ x₀)
    let V₁ := secondVertex c s D T h θ a (hu x₀) c₂ s₂ h₂ φ a₂
    let ρ₀ := ref.symm.toMonoidHom.comp (onLoops (D.unitSection (ContinuousMap.const _ 1)) q₀)
    let f := ρ₀.comp (onLoops up x₀)
    let m₁ := oldEdge c s
    let n₁ := RimSurgery.knotEdge (meridian s.normalCircle 1)
    let m₂ := oldEdge c₂ s₂
    let n₂ := RimSurgery.knotEdge (meridian s₂.normalCircle 1)
    let old := (left m₂ n₂).comp V₁.symm.toMonoidHom
    have hz (z) : X₁ (f z)=1 := (congrArg χ (ref.apply_symm_apply _)).trans (null z)
    have hs : oldSlope c s=f (SeamLongitudes.main g₀ (by omega))⁻¹ := by
      apply ref.eq_symm_apply.mpr
      exact (pushes_slope c s D h θ a).trans (congrArg (onLoops (D.unitSection (ContinuousMap.const _ 1)) q₀) core)
    obtain ⟨ψ₁,left₁,right₁,cyc₁⟩ := SuccessorCharacter.extend_character c s X₁ χK positive ((congrArg X₁ hs).trans (hz _)) pk
    have hs₂ : V₁ (oldSlope c₂ s₂)=left m₁ n₁ (f (MulAut.conj (OddPeripheralMarks.correctionLoop r) (SeamLongitudes.exceptional r))) := by
      have e := pushes_slope c₂ s₂ B₁ h₂ φ a₂
      change (oldMark c₂ s₂ B₁ h₂ φ a₂) _=_ at e
      change e₁ ((oldMark c₂ s₂ B₁ h₂ φ a₂) _) = _
      rw [e,core₂]
      exact (marked_pages c s D T h up lo x₀ θ a b hu hv ha hb _).1
    have hn₂ : ψ₁ (V₁ (oldSlope c₂ s₂))=1 := (congrArg ψ₁ hs₂).trans ((left₁ _).trans (hz _))
    have hp₂ := VerticalMeridian.second_positive c s D T h θ a (hu x₀) c₂ s₂ h₂ φ a₂ χK pk ψ₁ right₁
    obtain ⟨ψ₂,left₂,right₂,cyc₂⟩ := SuccessorCharacter.extend_character c₂ s₂ (ψ₁.comp V₁.toMonoidHom) χT hp₂ hn₂ pt
    have oldEq (y : GroupPushout m₁ n₁) : ψ₂ (old y)=ψ₁ y :=
      (left₂ _).trans (congrArg ψ₁ (V₁.apply_symm_apply y))
    let η := ψ₂.comp e₂.toMonoidHom
    have pos' : η (Boundary.meridian B₂.boundary q₀)=.ofAdd 1 :=
      (VerticalMeridian.successor_fiber c₂ s₂ B₁ T₂ h₂ φ a₂ (hu₂ x₀) ψ₂).trans ((right₂ _).trans pt)
    apply SuccessorCharacter.normalized_of η pos'
    · apply odd_null r
      · intro z
        have eqn := (terminal_pages c s D T h up lo x₀ θ a b hu hv ha hb c₂ s₂ T₂ h₂ φ a₂ hu₂ hv₂ miss₂ z).1
        exact (congrArg ψ₂ eqn).trans ((oldEq _).trans ((left₁ _).trans (hz z)))
      · intro z
        have eqn := (terminal_pages c s D T h up lo x₀ θ a b hu hv ha hb c₂ s₂ T₂ h₂ φ a₂ hu₂ hv₂ miss₂ z).2
        rw [←preferred] at eqn
        have val : X₁ (ρ₀ (mapBasedLoops lo λ₀ z))=1 :=
          (congrArg (fun y => X₁ (ref.symm y)) (DFunLike.congr_fun same z)).trans (hz z)
        exact (congrArg ψ₂ eqn).trans ((SuccessorCharacter.on_conj ψ₂ _ _).trans ((oldEq _).trans ((left₁ _).trans val)))
      · have start := solid _ (OddBridgeSolid.solid r (.refl q₀))
        rw [circuit] at start
        have eqn := marked_letter c s D T h θ a (hu x₀) c₂ s₂ T₂ h₂ φ a₂ b b₂ (hv x₀) (hu₂ x₀) (hv₂ x₀)
          ha hb ha₂ hb₂ miss₁ miss₂ start
        change ψ₂ (e₂ (onLoops (B₂.unitSection (ContinuousMap.const _ 1)) q₀ bridge))=1
        rw [circuit,eqn,map_mul,map_inv,right₂]
        change χT (BasedDiskGroup.toCenter s₂ (T₂.constantLongitude 1)) *
          (ψ₂ (old (right m₁ n₁ (BasedDiskGroup.toCenter s (T.constantLongitude 1),1))))⁻¹=1
        rw [oldEq,right₁]
        simpa only [z₁,z₂,inv_one,mul_one]
    · rintro ⟨localGroups,knot₁,knot₂⟩
      have h₀ := SuccessorCharacter.preliminary_cyclic (by omega : 0<g₀) p A arcs ss o v marks pos localGroups
      have ho := SuccessorCharacter.cyclic_transport ((rebase signed.choose).symm.trans ref.symm) h₀
      have h₁ := SuccessorCharacter.cyclic_transport V₁.symm (cyc₁ ho knot₁)
      exact SuccessorCharacter.cyclic_transport e₂.symm (cyc₂ h₁ knot₂)

end EmbeddedSurfaces.Geometry.Seed.OddVertical
#print axioms EmbeddedSurfaces.Geometry.Seed.OddVertical.two_vertical_normalized
