import EmbeddedSurfaces.Geometry.RimMeridianClass
import EmbeddedSurfaces.Geometry.SeedEvenAxisMarking
import EmbeddedSurfaces.Geometry.SeedEvenPeripheralMalnormal
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace EmbeddedSurfaces.Geometry.Seed.EvenMeridianMark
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
local notation "w" => SeamLongitudes.main (2*r) (by omega)

/-- The character, signed slope and faithful zero-character page in the old geometric vertex. -/
def OldData (hr : 0<r) : Prop := ∃ χ : OldGroup c s →* Zc,
    χ (oldMeridian c s)=.ofAdd 1 ∧ Injective U ∧ (∀ x, χ (U x)=1) ∧ oldSlope c s=U w

theorem central (x : Loops (Page g₀) x₀) : Commute (U x) (oldMeridian c s) := by
  let e := oldMark c s D h θ a
  apply (commute_map_iff e.injective).mp
  change Commute (e (e.symm _)) (e (oldMeridian c s))
  rw [MulEquiv.apply_symm_apply,VerticalMeridian.oldMark_meridian]
  exact MeridianClass.commutes D.boundary q₀ (onLoops up x₀ x)

/-- The signed geometric closure of every framed parallel commutes with the
centered meridian of its actual long arc. -/
theorem leaf_commutes {K : LongArc} (s : Cutoff K) (T : FramedTube s) :
    Commute (BasedDiskGroup.toCenter s (T.constantLongitude 1)) (meridian s.normalCircle 1) := by
  rw [← BasedDiskGroup.toCenter_meridian s]
  apply Commute.map
  have a := T.shell_commutes 1 (meridian (s.rimCircle s.d) 1)
  change Commute _ (onLoops ((s.shellInclusion).comp (s.rimCircle s.d)) 1 _) 
  rw [onLoops_comp]
  exact a

end EmbeddedSurfaces.Geometry.Seed.EvenMeridianMark
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenMeridianMark.OldData
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenMeridianMark.central
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenMeridianMark.leaf_commutes
