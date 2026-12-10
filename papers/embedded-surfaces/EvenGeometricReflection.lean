import ReflectionTransfer
import EvenGeometricKernel
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace EmbeddedSurfaces.Geometry.Seed.EvenGeometricReflection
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

abbrev leafMark {K : LongArc} (s : Cutoff K) (η : Loops _ (s.normalCircle 1) →* Zc)
    (positive : η (meridian s.normalCircle 1)=.ofAdd 1) : RecognizedTower.MarkedGroup :=
  { carrier := Loops _ (s.normalCircle 1), mark := ⟨η,meridian s.normalCircle 1,positive⟩ }

theorem physical (hr : 0<r) (stage : EvenFirstImage.CommonMarking r p A arcs o v c s D T h θ a hu)
    (edges : EvenAxisMarking.EdgeData r p A arcs o v c s D h θ a)
    (initial : EvenMeridianMark.OldData r p A arcs o v c s D h θ a hr)
    (cyclic : IsCyclic (Group.Abelianization (OldGroup c s)))
    (η : Loops _ (s.normalCircle 1) →* Zc) (positive : η (meridian s.normalCircle 1)=.ofAdd 1)
    (kn : SurgerySpan.KnotDatum (leafMark s η positive)) (mark : kn.longitude=long)
    (i j : Fin g₀) :
    CurveRecovery.reflectsCyclicConjugates (onLoops s₁ q₀)
      (EvenFirstWord.mixed (EvenFirstWord.pageLetter i false) (EvenFirstWord.pageLetter j true)) := by
  obtain ⟨χ,mu,faithful,null,sl⟩ := initial
  let g : RecognizedTower.MarkedGroup := {carrier:=OldGroup c s,mark:=⟨χ,oldMeridian c s,mu⟩}
  let S := basedDouble r hr
  let C := (peripheral (evenRegions r hr) ()).range
  let γ := evenBoundaryIso r hr
  let f : VerticalSeed.Horizontal (Loops (Page g₀) x₀) g :=
    ⟨U,faithful,fun z => (SuccessorCharacter.kernel χ (oldMeridian c s) mu cyclic) ▸ null z,
      fun z => (EvenMeridianMark.central r p A arcs o v c s D h θ a z).symm⟩
  have sl' : oldSlope c s=f.ι (VerticalSeed.w C γ) := by
    change oldSlope c s=U ((γ (.ofAdd 1)).val)
    rw [even_generator]
    exact sl
  have lm : m=VerticalSeed.l f C γ := by
    apply MonoidHom.ext
    intro z
    rw [TorusCoordinates.coordinates]
    change _ * (oldSlope c s)^z.2.toAdd=_ * (f.ι (VerticalSeed.w C γ))^z.2.toAdd
    rw [sl']
    rfl
  let J := ReflectionTransfer.change n lm
  let old := normalMark c s D T h θ a (hu x₀)
  let E := old.trans J
  have topEq (u : Loops (Page g₀) x₀) : J (ι u)=VerticalSeed.L (k:=leafMark s η positive) f C γ (f.ι u) :=
    ReflectionTransfer.change_left n lm (f.ι u)
  have sideEq : J ℓ₁=VerticalSeed.lon f C γ kn := by
    change J ℓ₁=VerticalSeed.J f C γ (kn.longitude,1)
    rw [mark]
    exact ReflectionTransfer.change_right n lm (long,1)
  have outside (v : Fin g₀) (b : Bool) : EvenFirstWord.pageLetter v b∉C := by
    rw [show C=Subgroup.zpowers W from even_peripheral_range r hr]
    rintro ⟨l,hz⟩
    apply edges.2 v b
    refine ⟨(1,.ofAdd l),?_⟩
    rw [TorusCoordinates.coordinates]
    change _^(0:ℤ)*(oldSlope c s)^l=U (EvenFirstWord.pageLetter v b)
    rw [zpow_zero,one_mul,sl,←(U).map_zpow]
    exact congrArg U hz
  apply ReflectionTransfer.via_double f C γ kn (onLoops s₁ q₀) S E _ _ _ _ _
    (EvenFirstWord.in_double r hr _ _) (outside i false) (outside j true)
  · intro u
    change J (ρ ((basedDouble r hr).symm (left C.subtype C.subtype u)))=_
    rw [base_upper,stage.1,topEq]
  · intro u
    change J (ρ ((basedDouble r hr).symm (right C.subtype C.subtype u)))=_
    rw [base_lower,stage.2.1]
    change J (MulAut.conj ℓ₁ (ι u))=_
    simp only [MulAut.conj_apply,map_mul,map_inv,topEq,sideEq]

end EmbeddedSurfaces.Geometry.Seed.EvenGeometricReflection
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenGeometricReflection.physical
