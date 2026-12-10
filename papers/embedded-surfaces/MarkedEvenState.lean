import ActualEvenFirstRigidity
import EmbeddedSurfaces.Geometry.RimPositivePushOff
import PowerTransport
import FiniteDiskTorsion
import GeometricDiskCentralizer
import TubeKnotAbelianization
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace EmbeddedSurfaces.Geometry.Seed.MarkedEvenState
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


/-- The same successor tube whose two page subgroups realize the even circuit has
signed cyclic abelianization and a derived-valued section. Its full exterior
inherits torsion-freeness from the actual knot groups. -/
theorem status (hr : 0<r) (stage : EvenFirstImage.CommonMarking r p A arcs o v c s D T h θ a hu)
    (initial : EvenMeridianMark.OldData r p A arcs o v c s D h θ a hr)
    (edges : EvenAxisMarking.EdgeData r p A arcs o v c s D h θ a)
    (η : Loops _ (s.normalCircle 1) →* Zc) (positive : η (meridian s.normalCircle 1)=.ofAdd 1)
    (leafcyc : IsCyclic (Group.Abelianization (Loops _ (s.normalCircle 1))))
    (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i)) (b : Path (DiskWhiskers.base p A arcs ss) (s₀ q₀)) :
    SuccessorCharacter.Normalized (Boundary.meridian (nextTube c s D T h).boundary q₀) (onLoops s₁ q₀) True ∧
    ((∀ i, IsMulTorsionFree (DiskAssembly.knotGroup arcs ss i)) →
      IsMulTorsionFree (Loops _ (s.normalCircle 1)) → IsMulTorsionFree (Loops _ (s₁ q₀))) := by
  obtain ⟨χ,mu,_,null,sl⟩ := initial
  obtain ⟨ψ,leftEq,rightEq,cyclic⟩ := SuccessorCharacter.extend_character c s χ η mu (sl ▸ null W) positive
  constructor
  · let φ := ψ.comp (ref).toMonoidHom
    have pos : φ (Boundary.meridian (nextTube c s D T h).boundary q₀)=.ofAdd 1 :=
      (VerticalMeridian.successor_fiber c s D T h θ a (hu x₀) ψ).trans ((rightEq _).trans positive)
    apply SuccessorCharacter.normalized_of φ pos
    · apply even_null r hr
      · intro z
        exact (congrArg ψ (stage.1 z)).trans ((leftEq _).trans (null z))
      · intro z
        exact (congrArg ψ (stage.2.1 z)).trans ((SuccessorCharacter.on_conj ψ _ _).trans ((leftEq _).trans (null z)))
    · intro _
      have h₀ := SuccessorCharacter.preliminary_cyclic (by omega : 0<2*r) p A arcs ss o v
        (fun i => Rim.KnotAbelianization.endCharacter (ts i)) (fun i => Rim.KnotAbelianization.end_positive (ts i))
        (fun i => (Rim.KnotAbelianization.endEquiv (ts i)).isCyclic.mpr inferInstance)
      have ho := SuccessorCharacter.cyclic_transport ((Rim.RoofStep.rebase b).symm.trans (oldMark c s D h θ a).symm) h₀
      exact SuccessorCharacter.cyclic_transport (ref).symm (cyclic ho leafcyc)
  · intro oldTF knotTF
    let marks := DiskAssembly.localMark arcs ss (fun i => Rim.KnotAbelianization.centerCharacter (ts i))
      (fun i => Rim.KnotAbelianization.center_positive (ts i))
    obtain ⟨roof,_,_⟩ := BasedDiskGroup.simultaneous_exit p A arcs ss o v (by omega)
    let ambient := ((oldMark c s D h θ a).trans (Rim.RoofStep.rebase b)).trans roof
    letI : ∀ i, IsMulTorsionFree (DiskAssembly.knotGroup arcs ss i) := oldTF
    letI : IsMulTorsionFree (Monoid.PushoutI (DiskAssembly.edgeMap arcs ss)) := FiniteDiskTorsion.ambient marks
    letI : IsMulTorsionFree (OldGroup c s) := Function.Injective.isMulTorsionFree ambient.toMonoidHom ambient.injective
    letI : IsMulTorsionFree (Loops _ (s.normalCircle 1)) := knotTF
    let N : Alexander.Marking _ := ⟨η,meridian s.normalCircle 1,positive⟩
    letI := TowerTorsion.amalgam m n edges.1 (Alexander.Rim.proj_split N).injective
    exact Function.Injective.isMulTorsionFree (ref).toMonoidHom (ref).injective
end EmbeddedSurfaces.Geometry.Seed.MarkedEvenState
#print axioms EmbeddedSurfaces.Geometry.Seed.MarkedEvenState.status
