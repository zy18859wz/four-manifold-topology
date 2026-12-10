import RimLongitudeLength
import EmbeddedSurfaces.Geometry.SeedOddAxisMarking

/-! Translation length of a based physical curve on the last segment tree in the odd seed. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4400000
namespace EmbeddedSurfaces.Geometry.Seed.OddGeometricAxis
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


/-- The actual section gives a particular signed word in the marked exterior,
and that word has translation length two in the segment tree of the second surgery. -/
def AxisAt (w : Loops (surface g₀) q₀) : Prop :=
    J (ρ w) = ℓβ₂ * ℓβ₁⁻¹ ∧
    ∃ (i : Injective mβ) (j : Injective n₂),
      let tree := Segment.tree mβ n₂ i j
      let x := J (ρ w)
      tree.translationLength x=2 ∧ tree.IsHyperbolic x ∧ FreeBoundary.RootFree x

/-- Both slope embeddings and the nonmembership tests for the physical
disk circuit on the outer tree follow from the concrete signed edge data. -/
theorem axis (stage : CommonMarking r p A arcs o v c s D T h θ a hu c₂ s₂ T₂ h₂ φ a₂ hu₂)
    (edges : OddAxisMarking.EdgeData r p A arcs o v c s D T h θ a hu c₂ s₂ h₂ φ a₂)
    (χ : Loops _ (s.normalCircle 1) →* Zc) (positive : χ (meridian s.normalCircle 1)=.ofAdd 1)
    (ψ : Loops _ (s₂.normalCircle 1) →* Zc) (positive₂ : ψ (meridian s₂.normalCircle 1)=.ofAdd 1)
    (null : χ l₁=1) (infinite : orderOf l₁=0) (null₂ : ψ l₂=1) (infinite₂ : orderOf l₂=0) :
    AxisAt r p A arcs o v c s D T h θ a hu c₂ s₂ T₂ h₂ φ a₂ hu₂ τ₀ := by
  let K : Alexander.Marking _ := ⟨χ,meridian s.normalCircle 1,positive⟩
  let N : Alexander.Marking _ := ⟨ψ,meridian s₂.normalCircle 1,positive₂⟩
  obtain ⟨i,j,_,_,η,det,slope,first⟩ := edges
  have eqn := (OddBetaAmbient.beta_word r p A arcs o v c s D T h θ a hu c₂ s₂ T₂ h₂ φ a₂ hu₂ stage).1
  refine ⟨eqn,j,(Alexander.Rim.proj_split N).injective,?_⟩
  dsimp only
  rw [eqn]
  exact PhysicalRimAxis.nested m K l₁ V₁ mβ N l₂ i j η det slope first null infinite null₂ infinite₂

/-- The root-freeness conclusion in the fundamental group of the actual open complement,
with the basepoint of its unit section. -/
theorem root_free {w : Loops (surface g₀) q₀}
    (atCurve : AxisAt r p A arcs o v c s D T h θ a hu c₂ s₂ T₂ h₂ φ a₂ hu₂ w) :
    FreeBoundary.RootFree (onLoops sFinal q₀ w) := by
  obtain ⟨_,i,j,_,_,primitive⟩ := atCurve
  let e := (lastMark).trans J
  intro x b eqn
  exact primitive (e x) b (((map_zpow e x b).symm).trans (congrArg e eqn))

end EmbeddedSurfaces.Geometry.Seed.OddGeometricAxis

#print axioms EmbeddedSurfaces.Geometry.Seed.OddGeometricAxis.AxisAt
#print axioms EmbeddedSurfaces.Geometry.Seed.OddGeometricAxis.axis
#print axioms EmbeddedSurfaces.Geometry.Seed.OddGeometricAxis.root_free
