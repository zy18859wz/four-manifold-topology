import RimLongitudeLength
import EmbeddedSurfaces.Geometry.SeedEvenAxisMarking

noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace EmbeddedSurfaces.Geometry.Seed.EvenGeometricAxis
open ProductMarking PageBoundary PageCover Amalgam Rim Rim.NormalUpdate Rim.Cutoff RimIncidence EvenVertical
attribute [local irreducible] ProductMarking.actual
variable (r : ℕ)
local notation "g₀" => 2*r
local notation "x₀" => south g₀
local notation "up" => Horizontal.upper g₀
local notation "lo" => Horizontal.lower g₀
local notation "q₀" => up x₀
local notation "λ₀" => Path.Homotopic.Quotient.mk (Horizontal.lambda g₀)

variable (p : StandardSphere 4) (A : Euclid 4 ≃L[ℝ] Puncture.Four) (arcs : Fin (2*r) → LongArc)
variable (o : Orientation 2 (surface (2*r))) (v : Orientation 4 (StandardSphere 4))
variable (c : Coordinates (preliminarySurface r p A arcs o v)) {k : LongArc} (s : Cutoff k)
variable (D : ProductTube (preliminarySurface r p A arcs o v).parametrization)
variable (T : FramedTube s) (h : Aligned c s D)
variable (θ : Circle) (a : Path (Horizontal.upper (2*r) (south (2*r))) (entry c s θ))
variable (b : Path (exitPoint c s θ) (Horizontal.lower (2*r) (south (2*r))))
variable (hu : ∀ y, Horizontal.upper (2*r) y ∈ access c s) (hv : ∀ y, Horizontal.lower (2*r) y ∈ access c s)
variable (ha : ∀ t, a t ∈ access c s) (hb : ∀ t, b t ∈ access c s)
local notation "s₀" => D.unitSection (ContinuousMap.const _ 1)
local notation "s₁" => (nextTube c s D T h).unitSection (ContinuousMap.const _ 1)
local notation "m" => oldEdge c s
local notation "n" => RimSurgery.knotEdge (meridian s.normalCircle 1)
local notation "ι" => (left m n).comp ((oldMark c s D h θ a).symm.toMonoidHom.comp ((onLoops s₀ q₀).comp (onLoops up x₀)))
local notation "ℓ₁" => right m n (BasedDiskGroup.toCenter s (T.constantLongitude 1),1)
local notation "ρ" => (normalMark c s D T h θ a (hu x₀)).toMonoidHom.comp (onLoops s₁ q₀)


local notation "U" => (oldMark c s D h θ a).symm.toMonoidHom.comp ((onLoops s₀ q₀).comp (onLoops up x₀))
local notation "long" => BasedDiskGroup.toCenter s (T.constantLongitude 1)

/-- The exact signed push-off word and its length on the actual segment tree. -/
def AxisAt (w : Loops (surface g₀) q₀) (i j : Fin g₀) : Prop :=
    ρ w = ι (EvenFirstWord.pageLetter i false) * ℓ₁ * ι (EvenFirstWord.pageLetter j true) * ℓ₁⁻¹ ∧
    ∃ (hi : Injective m) (hj : Injective n),
      let tree := Segment.tree m n hi hj
      tree.translationLength (ρ w)=4 ∧ tree.IsHyperbolic (ρ w)

theorem axis (stage : EvenFirstImage.CommonMarking r p A arcs o v c s D T h θ a hu)
    (edges : EvenAxisMarking.EdgeData r p A arcs o v c s D h θ a)
    (χ : Loops _ (s.normalCircle 1) →* Zc) (positive : χ (meridian s.normalCircle 1)=.ofAdd 1)
    (null : χ long=1) (infinite : orderOf long=0)
    (u₀ v₀ : unitInterval) (i j : Fin g₀) :
    AxisAt r p A arcs o v c s D T h θ a hu (toLoop (.mk (EvenFirstCircuit.circuit u₀ v₀ i j))) i j := by
  let N : Alexander.Marking _ := ⟨χ,meridian s.normalCircle 1,positive⟩
  obtain ⟨inj,out⟩ := edges
  have knot := (Alexander.Rim.proj_split N).injective
  have eqn := stage.2.2 u₀ v₀ i j
  refine ⟨eqn,inj,knot,?_⟩
  dsimp only
  rw [eqn]
  exact PhysicalRimAxis.four m n inj knot (long,1) _ _ (PhysicalRimAxis.longitude_out N long null infinite)
    (out i false) (out j true)

end EmbeddedSurfaces.Geometry.Seed.EvenGeometricAxis
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenGeometricAxis.AxisAt
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenGeometricAxis.axis
