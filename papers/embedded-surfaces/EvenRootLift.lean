import EvenGeometricAxis
import EmbeddedSurfaces.Geometry.SeedVerticalInitial
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace EmbeddedSurfaces.Geometry.Seed.EvenRootLift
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

/-- A proper power of the geometric normal push would give the same
proper power of the signed two-bank word in the whole disk exterior. -/
theorem lift_root (stage : EvenFirstImage.CommonMarking r p A arcs o v c s D T h θ a hu)
    (K : Group.Abelianization (Loops _ (s.normalCircle 1)) ≃* Zc)
    (positive : K (Group.Abelianization.of (meridian s.normalCircle 1))=.ofAdd 1)
    (null : K (Group.Abelianization.of long)=1)
    (u₀ v₀ : unitInterval) (i j : Fin g₀)
    (old : FreeBoundary.RootFree (VerticalInitial.upperPush g₀ p A arcs D
      (EvenFirstWord.pageLetter i false * EvenFirstWord.pageLetter j true))) :
    FreeBoundary.RootFree (onLoops s₁ q₀ (toLoop (.mk (EvenFirstCircuit.circuit u₀ v₀ i j)))) := by
  let e := oldMark c s D h θ a
  let kill := RimSurgery.collapse m (meridian s.normalCircle 1) K positive
  let detect := e.toMonoidHom.comp (kill.comp (normalMark c s D T h θ a (hu x₀)).toMonoidHom)
  have dead : kill ℓ₁=1 := by
    rw [RimSurgery.collapse_knot,null]
    exact zpow_zero _
  have inc (x : Loops (Page g₀) x₀) : e (kill (ι x))=VerticalInitial.upperPush g₀ p A arcs D x := by
    change e (kill (left m n (e.symm _)))=_
    rw [RimSurgery.collapse_old,MulEquiv.apply_symm_apply]
    rfl
  have hit : detect (onLoops s₁ q₀ (toLoop (.mk (EvenFirstCircuit.circuit u₀ v₀ i j)))) =
      VerticalInitial.upperPush g₀ p A arcs D (EvenFirstWord.pageLetter i false * EvenFirstWord.pageLetter j true) := by
    change e (kill (ρ _))=_
    rw [stage.2.2]
    have reduced (x y : Loops (Page g₀) x₀) : kill (ι x * ℓ₁ * ι y * ℓ₁⁻¹) = kill (ι x) * kill (ι y) := by
      simp only [map_mul,map_inv,dead,inv_one,mul_one]
    rw [reduced,map_mul,inc,inc,map_mul]
  intro x l eqn
  exact old (detect x) l (((map_zpow detect x l).symm.trans (congrArg detect eqn)).trans hit)
end EmbeddedSurfaces.Geometry.Seed.EvenRootLift
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenRootLift.lift_root
