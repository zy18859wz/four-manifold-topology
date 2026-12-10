import EmbeddedSurfaces.Geometry.SeedOddBetaAmbient
import EmbeddedSurfaces.Geometry.RimSuccessorCharacter
import EmbeddedSurfaces.Algebra.TorusCoordinates

/-! Signed edge maps of the two actual odd vertical replacements. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4400000
namespace EmbeddedSurfaces.Geometry.Seed.OddAxisMarking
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
/-- Marking of the actual β₂-based second segment, including injectivity of
both torus maps. The first coordinate in either edge is the signed meridian. -/
def EdgeData : Prop :=
    Injective m ∧ Injective mβ ∧
    mβ (.ofAdd 1,1)=oldMeridian c₂ s₂ ∧
    V₁ (mβ (1,.ofAdd 1))=left m n (f w₂) ∧
    ∃ χ : GroupPushout m n →* Zc,
      (∀ z, χ (V₁ (mβ z))=z.1) ∧ (∀ z, V₁ (mβ (1,z))∈(left m n).range) ∧ χ leaf₁=1

include hv ha hb in
theorem edges (χ : OldGroup c s →* Zc) (K : Alexander.Marking (Loops _ (s.normalCircle 1)))
    (mu : χ (oldMeridian c s)=.ofAdd 1) (faithful : Injective f) (null : ∀ z, χ (f z)=1)
    (localMu : K.meridian=meridian s.normalCircle 1) (zero : K.character l₁=1)
    (core : sourceSlope c s θ a=onLoops up x₀ w₁)
    (core₂ : sourceSlope c₂ s₂ φ a₂=onLoops up x₀ (MulAut.conj d₀ w₂)) :
    EdgeData r p A arcs o v c s D T h θ a hu c₂ s₂ h₂ φ a₂ := by
  have slope₁ : oldSlope c s=f w₁ := by
    apply (ref).eq_symm_apply.mpr
    exact (pushes_slope c s D h θ a).trans (congrArg (onLoops s₀ q₀) core)
  have hn : χ (oldSlope c s)=1 := (congrArg χ slope₁).trans (null _)
  have i₁ : Injective m := TorusCoordinates.injective m χ mu hn (fun fin =>
    OddSeamOrder.infinite_main r (faithful.isOfFinOrder_iff.mp (slope₁ ▸ fin)))
  have positive : K.character (meridian s.normalCircle 1)=.ofAdd 1 := localMu ▸ K.positive
  obtain ⟨η,leftEq,rightEq,_⟩ := SuccessorCharacter.extend_character c s χ K.character mu hn positive
  let ψ := η.comp (V₁).toMonoidHom
  obtain ⟨base,slope⟩ := OddBetaAmbient.beta_edge r p A arcs o v c s D T h θ a b hu hv ha hb c₂ s₂ h₂ φ a₂ core₂
  have hμ : ψ (TorusCoordinates.meridian mβ)=.ofAdd 1 := by
    change η (V₁ (mβ (.ofAdd 1,1)))=_
    rw [base]
    exact VerticalMeridian.second_positive c s D T h θ a (hu x₀) c₂ s₂ h₂ φ a₂ K.character positive η rightEq
  have hz : ψ (TorusCoordinates.slope mβ)=1 := (congrArg η slope).trans ((leftEq _).trans (null _))
  have rightInj : Injective n := by
    let M : Alexander.Marking _ := ⟨K.character,meridian s.normalCircle 1,positive⟩
    exact (Alexander.Rim.proj_split M).injective
  have leftInj : Injective (left m n) := by
    apply Monoid.PushoutI.of_injective (i:=false)
    rintro (_|_); exact i₁; exact rightInj
  have inf : ¬IsOfFinOrder (TorusCoordinates.slope mβ) := fun fin =>
    OddSeamOrder.infinite_other r (faithful.isOfFinOrder_iff.mp (leftInj.isOfFinOrder_iff.mp
      (slope ▸ (Function.Injective.isOfFinOrder_iff («f»:=(V₁).toMonoidHom) (V₁).injective).mpr fin)))
  refine ⟨i₁,TorusCoordinates.injective mβ ψ hμ hz inf,base,slope,η,TorusCoordinates.detect mβ ψ hμ hz,?_,
    (rightEq _).trans zero⟩
  intro z
  refine ⟨(f w₂)^z.toAdd,?_⟩
  have power := TorusCoordinates.coordinates mβ (1,z)
  change mβ (1,z)=(TorusCoordinates.meridian mβ)^(0:ℤ)*(mβ (1,.ofAdd 1))^z.toAdd at power
  rw [zpow_zero,one_mul] at power
  calc
    left m n ((f w₂)^z.toAdd)=(left m n (f w₂))^z.toAdd := map_zpow ..
    _=(V₁ (mβ (1,.ofAdd 1)))^z.toAdd := congrArg (fun t => t^z.toAdd) slope.symm
    _=V₁ (mβ (1,z)) := (map_zpow (V₁) _ _).symm.trans (congrArg (V₁) power.symm)

end EmbeddedSurfaces.Geometry.Seed.OddAxisMarking
#print axioms EmbeddedSurfaces.Geometry.Seed.OddAxisMarking.edges
