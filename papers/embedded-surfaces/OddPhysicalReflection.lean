import OddMarkedPower
import OddMarkedTransfer
import OddFirstFiber
import EvenReflectKnot
import EmbeddedSurfaces.Geometry.SeedOddBetaPresentation
import EmbeddedSurfaces.Algebra.SignedCyclicRange
import MarkedIntervalKernel
import RimLongitudeLength
import EmbeddedSurfaces.Geometry.SeedOddInitialTest
import EmbeddedSurfaces.Geometry.SeedOddAxisMarking
import EmbeddedSurfaces.Geometry.SeedEvenMeridianMark
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6300
namespace EmbeddedSurfaces.Geometry.Seed.OddPhysicalReflection
open OddFirstImage OddVertical ProductMarking PageBoundary PageCover Amalgam Rim Rim.NormalUpdate Rim.Cutoff RimIncidence
attribute [local irreducible] ProductMarking.actual
variable (r : ℕ)
local notation "g₀" => 2*r+1
local notation "x₀" => south g₀
local notation "up" => Horizontal.upper g₀
local notation "lo" => Horizontal.lower g₀
local notation "q₀" => up x₀
local notation "C₀" => (peripheral (oddRegions r) false).range
local notation "W₀" => (peripheral (oddRegions r) true).range
local notation "H" => oddPhysical r (.refl q₀)
local notation "bridge" => oddBridge r (.refl q₀)
local notation "λ₀" => Path.Homotopic.Quotient.mk (Horizontal.lambda g₀)

variable (p : StandardSphere 4) (A : Euclid 4 ≃L[ℝ] Puncture.Four) (arcs : Fin (2*r+1) → LongArc)
variable (o : Orientation 2 (surface (2*r+1))) (v : Orientation 4 (StandardSphere 4))
variable (c : Coordinates (preliminarySurface r p A arcs o v)) {k : LongArc} (s : Cutoff k)
variable (D : ProductTube (preliminarySurface r p A arcs o v).parametrization)
variable (T : FramedTube s) (h : Aligned c s D)
variable (θ : Circle) (a : Path (Horizontal.upper (2*r+1) (south (2*r+1))) (entry c s θ))
variable (b : Path (exitPoint c s θ) (Horizontal.lower (2*r+1) (south (2*r+1))))
variable (hu : ∀ y, Horizontal.upper (2*r+1) y ∈ access c s) (hv : ∀ y, Horizontal.lower (2*r+1) y ∈ access c s)
variable (ha : ∀ t, a t ∈ access c s) (hb : ∀ t, b t ∈ access c s)
variable (c₂ : Coordinates (c.replacement k)) {k₂ : LongArc} (s₂ : Cutoff k₂)
variable (T₂ : FramedTube s₂) (h₂ : Aligned c₂ s₂ (nextTube c s D T h))
variable (φ : Circle) (a₂ : Path (Horizontal.upper (2*r+1) (south (2*r+1))) (entry (F:=c.replacement k) c₂ s₂ φ))
variable (b₂ : Path (exitPoint (F:=c.replacement k) c₂ s₂ φ) (Horizontal.lower (2*r+1) (south (2*r+1))))
variable (hu₂ : ∀ y, Horizontal.upper (2*r+1) y ∈ access (F:=c.replacement k) c₂ s₂)
variable (hv₂ : ∀ y, Horizontal.lower (2*r+1) y ∈ access (F:=c.replacement k) c₂ s₂)
variable (ha₂ : ∀ t, a₂ t ∈ access (F:=c.replacement k) c₂ s₂) (hb₂ : ∀ t, b₂ t ∈ access (F:=c.replacement k) c₂ s₂)
variable (miss₁ : ∀ t, (route (F:=c.replacement k) c₂ s₂ φ a₂ b₂) t ∈ access c s)
variable (miss₂ : ∀ t, (route c s θ a b) t ∈ access (F:=c.replacement k) c₂ s₂)
local notation "r₁" => Path.Homotopic.Quotient.mk (route c s θ a b)
local notation "r₂" => Path.Homotopic.Quotient.mk (route (F:=c.replacement k) c₂ s₂ φ a₂ b₂)
local notation "ref" => oldMark c s D h θ a
local notation "V₁" => secondVertex c s D T h θ a (hu x₀) c₂ s₂ h₂ φ a₂
local notation "m" => oldEdge c s
local notation "n" => RimSurgery.knotEdge (meridian s.normalCircle 1)
local notation "m₂" => oldEdge c₂ s₂
local notation "n₂" => RimSurgery.knotEdge (meridian s₂.normalCircle 1)
local notation "D₁" => nextTube c s D T h
local notation "D₂" => nextTube c₂ s₂ D₁ T₂ h₂
local notation "s₀" => D.unitSection (ContinuousMap.const _ 1)
local notation "s₁" => (D₁).unitSection (ContinuousMap.const _ 1)
local notation "sFinal" => (D₂).unitSection (ContinuousMap.const _ 1)
local notation "firstMark" => normalMark c s D T h θ a (hu x₀)
local notation "lastMark" => normalMark c₂ s₂ D₁ T₂ h₂ φ a₂ (hu₂ x₀)
local notation "ρ₀" => (ref).symm.toMonoidHom.comp (onLoops s₀ q₀)
local notation "f" => (ρ₀).comp (onLoops up x₀)
local notation "old" => (left m₂ n₂).comp (V₁).symm.toMonoidHom
local notation "ρ" => (lastMark).toMonoidHom.comp (onLoops sFinal q₀)
local notation "l₁" => BasedDiskGroup.toCenter s (T.constantLongitude 1)
local notation "l₂" => BasedDiskGroup.toCenter s₂ (T₂.constantLongitude 1)


local notation "F₀" => (old).comp ((left m n).comp f)
local notation "L₁" => old (right m n (l₁,1))
local notation "L₂" => right m₂ n₂ (l₂,1)
local notation "d₀" => OddPeripheralMarks.correctionLoop r
local notation "τ₀" => toLoop (.mk (OddProductDisk.circuit r))


local notation "c₀" => (V₁).symm (left m n (f d₀))
local notation "mβ" => whiskeredEdge m₂ c₀
local notation "J" => changeWhisker m₂ n₂ c₀
local notation "leaf₁" => right m n (l₁,1)
local notation "ℓβ₁" => left mβ n₂ ((V₁).symm leaf₁)
local notation "ℓβ₂" => right mβ n₂ (l₂,1)
local notation "fβ" => (left mβ n₂).comp ((V₁).symm.toMonoidHom.comp ((left m n).comp f))


local notation "w₁" => (SeamLongitudes.main g₀ (by omega))⁻¹
local notation "w₂" => SeamLongitudes.exceptional r
local notation "μ₀" => left m n (oldMeridian c s)
local notation "fiber" => (firstMark) (Boundary.meridian (D₁).boundary q₀)
local notation "ρ₁" => (firstMark).toMonoidHom.comp (onLoops s₁ q₀)

open VerticalSeed RecognizedTower DoubleEmbedding
local notation "W" => Subgroup.zpowers w₂
private def ηw : Zc ≃* W :=
  SignedCyclicRange.signedRange (zpowersHom _ w₂) (MulEquiv.refl _) w₂ (zpow_one _) (OddSeamOrder.infinite_other r)
private theorem posW : ((ηw r (.ofAdd 1)):Loops (Page g₀) x₀)=w₂ := zpow_one _

theorem physical (hr : 0<r) (stage : CommonMarking r p A arcs o v c s D T h θ a hu c₂ s₂ T₂ h₂ φ a₂ hu₂)
    (edge : OddFirstFiber.ExactEdge r p A arcs o v c s D T h θ a hu c₂ s₂ h₂ φ a₂)
    (χ : OldGroup c s →* Zc) (positive : χ (oldMeridian c s)=.ofAdd 1) (faithful : Injective f)
    (null : ∀ z, χ (f z)=1) (sl : oldSlope c s=f w₁) (cyc : IsCyclic (Group.Abelianization (OldGroup c s)))
    (χ₁ : Loops _ (s.normalCircle 1) →* Zc) (hp : χ₁ (meridian s.normalCircle 1)=.ofAdd 1)
    (kn : SurgerySpan.KnotDatum (EvenGeometricReflection.leafMark s χ₁ hp)) (long : kn.longitude=l₁)
    (χ₂ : Loops _ (s₂.normalCircle 1) →* Zc) (hp₂ : χ₂ (meridian s₂.normalCircle 1)=.ofAdd 1)
    (kn₂ : SurgerySpan.KnotDatum (EvenGeometricReflection.leafMark s₂ χ₂ hp₂)) (long₂ : kn₂.longitude=l₂) :
    CurveRecovery.reflectsCyclicConjugates (onLoops sFinal q₀) τ₀ ∧
    MarkedTreePull.Axis (Boundary.meridian (D₂).boundary q₀) (onLoops sFinal q₀ τ₀) ∧
    (IsMulTorsionFree (OldGroup c s) → PowerTransport.Clean (Boundary.meridian (D₂).boundary q₀) (onLoops sFinal q₀ τ₀)) := by
  let g : MarkedGroup := ⟨OldGroup c s,⟨χ,oldMeridian c s,positive⟩⟩
  let u : Horizontal (Loops (Page g₀) x₀) g := ⟨f,faithful,
    fun z => (SuccessorCharacter.kernel χ (oldMeridian c s) positive cyc) ▸ null z,by
      intro z
      apply (commute_map_iff (ref).injective).mp
      change Commute ((ref) (oldMeridian c s)) ((ref) ((ref).symm _))
      rw [MulEquiv.apply_symm_apply,VerticalMeridian.oldMark_meridian]
      exact (MeridianClass.commutes D.boundary q₀ (onLoops up x₀ z)).symm⟩
  let γ := OddPeripheralMarks.mainIso r
  let η := ηw r
  let one := EvenGeometricReflection.leafMark s χ₁ hp
  let two := EvenGeometricReflection.leafMark s₂ χ₂ hp₂
  let mid := afterFirst u C₀ γ kn
  let E := (W).map (incl C₀)
  let coord := secondCoordinate C₀ W η
  let L₀ := L (k:=one) u C₀ γ
  let Lmid := L (k:=two) mid E coord
  have lm : m=l u C₀ γ := by
    apply MonoidHom.ext
    intro z
    rw [TorusCoordinates.coordinates]
    let mu : OldGroup c s := oldMeridian c s
    change mu^z.1.toAdd * (oldSlope c s)^z.2.toAdd=mu^z.1.toAdd * (u.ι (VerticalSeed.w C₀ γ))^z.2.toAdd
    have eqn : oldSlope c s=u.ι (VerticalSeed.w C₀ γ) := by
      change oldSlope c s=f ((γ (.ofAdd 1)).val)
      rw [OddPeripheralMarks.main_generator]
      exact sl
    rw [eqn]
  let M := ReflectionTransfer.change n lm
  have cμ := ReflectionTransfer.change_left n lm (oldMeridian c s)
  have cl (x) := ReflectionTransfer.change_left n lm (f x)
  have cℓ : M leaf₁=lon u C₀ γ kn := by
    change M leaf₁=VerticalSeed.J u C₀ γ (kn.longitude,1)
    rw [long]
    exact ReflectionTransfer.change_right n lm _
  let V := (V₁).trans M
  have edge₂ (z) : V (mβ z)=l mid E coord z := by
    change M (V₁ (mβ z))=_
    rw [edge,map_mul,map_zpow,map_zpow,cμ,cl]
    have goalH : mid.ι (w E coord)=L₀ (f w₂) := by
      change extension u C₀ γ kn (incl C₀ ((η (.ofAdd 1)).val))=_
      rw [extension_base,posW]; rfl
    let b := PreliminarySpectrum.rim g one (VerticalSeed.h u C₀ γ) (u.central _)
    have baseμ : b.mark.meridian=L₀ (oldMeridian c s) :=
      ConcreteRimStep.meridian_identification g.mark one.mark u.ι (VerticalSeed.w C₀ γ) (u.central _)
    change L₀ (oldMeridian c s)^z.1.toAdd * L₀ (f w₂)^z.2.toAdd=
      b.mark.meridian^z.1.toAdd * (mid.ι (w E coord))^z.2.toAdd
    rw [baseμ,goalH]
  let N := diagramEquiv mβ n₂ (l mid E coord) n₂ V (.refl _) (.refl _) edge₂ (fun _ => rfl)
  have leftN (x) : N (left mβ n₂ x)=Lmid (V x) := by
    change congrMap mβ n₂ (l mid E coord) n₂ V (.refl _) (.refl _) edge₂ (fun _ => rfl) (left mβ n₂ x)=_
    unfold congrMap; rw [lift_left]; rfl
  have rightN (x) : N (right mβ n₂ x)=VerticalSeed.J (k:=two) mid E coord x := by
    change congrMap mβ n₂ (l mid E coord) n₂ V (.refl _) (.refl _) edge₂ (fun _ => rfl) (right mβ n₂ x)=_
    unfold congrMap; rw [lift_right]; rfl
  have topN (x) : N (fβ x)=Lmid (L₀ (f x)) := by
    change N (left mβ n₂ ((V₁).symm (left m n (f x))))=_
    rw [leftN]
    change Lmid (M (V₁ ((V₁).symm _)))=_
    rw [MulEquiv.apply_symm_apply,cl]
  have firstN : N ℓβ₁=Lmid (lon u C₀ γ kn) := by
    rw [leftN]
    change Lmid (M (V₁ ((V₁).symm leaf₁)))=_
    rw [MulEquiv.apply_symm_apply,cℓ]
  have lastN : N ℓβ₂=lon mid E coord kn₂ := by
    rw [rightN]; change _=VerticalSeed.J (k:=two) mid E coord (kn₂.longitude,1); rw [long₂]
  let S:=OddBetaPresentation.presentation r
  let A':=((lastMark).trans J).trans N
  obtain ⟨letter,top,bot⟩:= OddBetaAmbient.beta_word r p A arcs o v c s D T h θ a hu c₂ s₂ T₂ h₂ φ a₂ hu₂ stage
  have physicalWord : A' (onLoops sFinal q₀ τ₀) = lon mid E coord kn₂*(Lmid (lon u C₀ γ kn))⁻¹ := by
    refine (congrArg N letter).trans ?_
    rw [map_mul,map_inv,lastN,firstN]
  constructor
  · refine ReflectionTransfer.via_hnn u C₀ γ kn W η kn₂ (onLoops sFinal q₀) S A' τ₀ (OddBetaPresentation.positive_letter r) ?_ ?_ ?_
    · intro x
      have e := OddBetaPresentation.upper_page r x
      rw [Based.based_refl] at e
      rw [←e,MulEquiv.symm_apply_apply]
      exact (congrArg N (top x)).trans (topN x)
    · intro x
      rw [←OddBetaPresentation.lower_page r x,MulEquiv.symm_apply_apply]
      refine (congrArg N (bot x)).trans ?_
      simp only [MulAut.conj_apply,map_mul,map_inv,firstN,topN]
      rfl
    · refine (congrArg N letter).trans ?_
      rw [map_mul,map_inv,lastN,firstN]
  · let b := Boundary.meridian (D₂).boundary q₀
    have conjS := MeridianClass.successor c₂ s₂ D₁ T₂ h₂ φ a₂ (hu₂ x₀)
    have conjJ := (J).toMonoidHom.map_isConj conjS
    have qJ : IsConj (J ((lastMark) b)) (right mβ n₂ (meridian s₂.normalCircle 1,1)) := by
      apply conjJ.trans
      change IsConj (J (right m₂ n₂ (meridian s₂.normalCircle 1,1))) _
      rw [whisker_right]
      exact IsConj.symm (isConj_iff.mpr ⟨left mβ n₂ c₀,rfl⟩)
    have cN := N.toMonoidHom.map_isConj qJ
    have cFinal : IsConj (A' b) (VerticalSeed.J (k:=two) mid E coord (two.mark.meridian,1)) :=
      (rightN (meridian s₂.normalCircle 1,1)) ▸ cN
    have disj : W ⊓ C₀=⊥ := by rw [OddBetaPresentation.main_range]; exact OddInitialTest.boundaries r hr
    exact physical_odd_power u C₀ γ kn W η kn₂ A' b _ (physicalWord.trans (odd_first_word u C₀ γ kn W η kn₂).symm)
      cFinal (MeridianClass.commutes (D₂).boundary q₀ τ₀).symm disj

end EmbeddedSurfaces.Geometry.Seed.OddPhysicalReflection
#print axioms EmbeddedSurfaces.Geometry.Seed.OddPhysicalReflection.physical
