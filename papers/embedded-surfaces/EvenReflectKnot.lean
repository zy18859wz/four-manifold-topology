import EvenGeometricReflection
import TubeKnotAbelianization
import EmbeddedSurfaces.Geometry.SeedNormalAbelianization
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace EmbeddedSurfaces.Geometry.Seed.EvenReflectKnot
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

local notation "ref" => normalMark c s D T h θ a (hu x₀)
local notation "fiber" => (ref) (Boundary.meridian (nextTube c s D T h).boundary q₀)
local notation "μ₀" => left m n (oldMeridian c s)
local notation "W" => SeamLongitudes.main (2*r) (by omega)

open Rim.KnotAbelianization

abbrev localGroup {k : LongArc} (s : Cutoff k) := Loops _ (s.normalCircle 1)

/-- The classical hyperbolic-knot group hypotheses used by the general
vertical-seed library, exposed only at the one vertical knot. -/
structure LocalFacts {k : LongArc} (s : Cutoff k) : Prop where
  torsionFree : IsMulTorsionFree (localGroup s)
  centralizers : ∀ v : localGroup s, v≠1 → ∀ x y : localGroup s, Commute x v → Commute y v → Commute x y
  nonsolvable : ¬Group.IsSolvable (localGroup s)

private theorem independent {B : Type*} [Group B] (η : B →* Zc) (μ x : B)
    (pos : η μ=.ofAdd 1) (zero : η x=1) (inf : orderOf x=0) (a : ℤ) (ha : a≠0) : x^a∉Subgroup.zpowers μ := by
  rintro ⟨z,hz⟩
  change μ^z=x^a at hz
  have eqn := congrArg η hz
  rw [map_zpow,map_zpow,pos,zero,one_zpow] at eqn
  have zz : z=0 := by simpa using congrArg Multiplicative.toAdd eqn
  rw [zz,zpow_zero] at hz
  exact ha ((injective_zpow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp inf)) (hz.symm.trans (zpow_zero x).symm))

private def datum {k : LongArc} (s : Cutoff k) (T : FramedTube s) (inf : orderOf (longitude T)=0)
    (facts : LocalFacts s) : SurgerySpan.KnotDatum (EvenGeometricReflection.leafMark s (centerCharacter T) (center_positive T)) where
  longitude := BasedDiskGroup.toCenter s (longitude T)
  commutes := (EvenMeridianMark.leaf_commutes s (preferred T)).symm
  independent := independent (centerCharacter T) _ _ (center_positive T) (longitude_null T)
    (((BasedDiskGroup.toCenter s).orderOf_eq _).trans inf)
  nullHomology := by
    rw [←Group.Abelianization.ker_of]
    apply (centerEquiv T).injective
    exact (longitude_null T).trans (centerEquiv T).map_one.symm
  ab := centerEquiv T
  positive := center_positive T
  torsionFree := facts.torsionFree
  centralizers := facts.centralizers
  nonsolvable := facts.nonsolvable

theorem reflect (hr : 0<r) (T₀ : FramedTube s)
    (stage : EvenFirstImage.CommonMarking r p A arcs o v c s D (preferred T₀) h θ a hu)
    (edges : EvenAxisMarking.EdgeData r p A arcs o v c s D h θ a)
    (initial : EvenMeridianMark.OldData r p A arcs o v c s D h θ a hr)
    (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i)) (b : Path (DiskWhiskers.base p A arcs ss) (s₀ q₀))
    (infinite : orderOf (longitude T₀)=0) (facts : LocalFacts s) (i j : Fin g₀) :
    CurveRecovery.reflectsCyclicConjugates (onLoops ((nextTube c s D (preferred T₀) h).unitSection (.const _ 1)) q₀)
      (EvenFirstWord.mixed (EvenFirstWord.pageLetter i false) (EvenFirstWord.pageLetter j true)) := by
  obtain ⟨ab,_,_⟩ := SurfaceFactor.geometric_abelianization p A arcs ss o v (fun i => endEquiv (ts i))
    (fun i => end_positive (ts i)) (by omega)
  let e := (oldMark c s D h θ a).trans (Rim.RoofStep.rebase b)
  have cyclic := (e.abelianizationCongr.trans ab).isCyclic.mpr (inferInstance : IsCyclic Zc)
  exact EvenGeometricReflection.physical r p A arcs o v c s D (preferred T₀) h θ a hu hr stage edges initial cyclic
    (centerCharacter T₀) (center_positive T₀) (datum s T₀ infinite facts) rfl i j

end EmbeddedSurfaces.Geometry.Seed.EvenReflectKnot
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenReflectKnot.LocalFacts
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenReflectKnot.reflect
