import EmbeddedSurfaces.Geometry.SeedEvenFirstCircuit
import EmbeddedSurfaces.Geometry.RimIteratedPages
import EmbeddedSurfaces.Geometry.SeedVerticalInitial

/-! Both physical page images and the first circuit under a single marking
of the actual successor tube. The based circuit can use arbitrary points on
the south edge and carries the signed bank choices. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace EmbeddedSurfaces.Geometry.Seed.EvenFirstImage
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

def CommonMarking : Prop :=
    (∀ z, ρ (onLoops up x₀ z)=ι z) ∧
    (∀ z, ρ (mapBasedLoops lo λ₀ z)=MulAut.conj ℓ₁ (ι z)) ∧
    ∀ (u₀ v₀ : unitInterval) (i j : Fin g₀),
      ρ (toLoop (.mk (EvenFirstCircuit.circuit u₀ v₀ i j)))=
        ι (EvenFirstWord.pageLetter i false) * ℓ₁ * ι (EvenFirstWord.pageLetter j true) * ℓ₁⁻¹

include hv ha hb in
theorem marked (preferred : λ₀=.mk (route c s θ a b))
    (initial : ∀ z, onLoops s₀ q₀ (mapBasedLoops lo λ₀ z)=onLoops s₀ q₀ (onLoops up x₀ z)) :
    CommonMarking r p A arcs o v c s D T h θ a hu := by
  have top (z) : ρ (onLoops up x₀ z)=ι z := (marked_pages c s D T h up lo x₀ θ a b hu hv ha hb z).1
  have bot (z) : ρ (mapBasedLoops lo λ₀ z)=MulAut.conj ℓ₁ (ι z) := by
    have e := (marked_pages c s D T h up lo x₀ θ a b hu hv ha hb z).2
    rw [←preferred] at e
    exact e.trans (congrArg (fun t => MulAut.conj ℓ₁ (left m n ((oldMark c s D h θ a).symm t))) (initial z))
  refine ⟨top,bot,?_⟩
  intro u₀ v₀ i j
  rw [EvenFirstCircuit.circuit_word,EvenFirstWord.mixed,map_mul,top,bot,MulAut.conj_apply]
  group

end EmbeddedSurfaces.Geometry.Seed.EvenFirstImage
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenFirstImage.marked
