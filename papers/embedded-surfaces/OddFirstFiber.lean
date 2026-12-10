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
set_option maxHeartbeats 4400000
namespace EmbeddedSurfaces.Geometry.Seed.OddFirstFiber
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
include hv ha hb in
theorem exact_mark (hr : 0<r) (χ : OldGroup c s →* Zc) (η : Loops _ (s.normalCircle 1) →* Zc)
    (mu : χ (oldMeridian c s)=.ofAdd 1) (positive : η (meridian s.normalCircle 1)=.ofAdd 1)
    (faithful : Injective f) (null : ∀ z, χ (f z)=1) (zero : η l₁=1) (infinite : orderOf l₁=0)
    (core : sourceSlope c s θ a=onLoops up x₀ w₁) (preferred : λ₀=r₁)
    (same : ∀ z, onLoops s₀ q₀ (mapBasedLoops lo λ₀ z)=onLoops s₀ q₀ (onLoops up x₀ z)) :
    fiber=μ₀ := by
  let N : Alexander.Marking _ := ⟨η,meridian s.normalCircle 1,positive⟩
  let x := OddInitialTest.probe r hr
  let z := (onLoops up x₀ x)*(mapBasedLoops lo λ₀ x)
  have sl : oldSlope c s=f w₁ := by
    apply (ref).eq_symm_apply.mpr
    exact (pushes_slope c s D h θ a).trans (congrArg (onLoops s₀ q₀) core)
  have hn : χ (oldSlope c s)=1 := (congrArg χ sl).trans (null w₁)
  have infS : ¬IsOfFinOrder (oldSlope c s) := by
    rw [sl]; exact fun h => OddSeamOrder.infinite_main r (faithful.isOfFinOrder_iff.mp h)
  have oldPos : ∀ z, χ (m z)=z.1 := TorusCoordinates.detect m χ mu hn
  have inj := TorusCoordinates.injective m χ mu hn infS
  have knot := (Alexander.Rim.proj_split N).injective
  let tr := Segment.tree m n inj knot
  have away : f x∉(m).range := by
    rintro ⟨⟨u,v⟩,eqn⟩
    have fst : u=1 := (oldPos (u,v)).symm.trans ((congrArg χ eqn).trans (null _))
    subst u
    rw [TorusCoordinates.coordinates] at eqn
    change _^(0:ℤ) * (oldSlope c s)^v.toAdd=f x at eqn
    rw [zpow_zero,one_mul,sl] at eqn
    exact OddInitialTest.probe_out r hr ⟨v.toAdd,faithful (((f).map_zpow w₁ v.toAdd).trans eqn)⟩
  have central (u : Loops (Page g₀) x₀) : Commute (f u) (oldMeridian c s) := by
    apply (commute_map_iff (ref).injective).mp
    change Commute ((ref) ((ref).symm _)) ((ref) (oldMeridian c s))
    rw [MulEquiv.apply_symm_apply,VerticalMeridian.oldMark_meridian]
    exact MeridianClass.commutes D.boundary q₀ (onLoops up x₀ u)
  have base : μ₀=right m n (meridian s.normalCircle 1,1) := by
    refine (edge_identification m n ((.ofAdd 1),1)).trans ?_
    apply congrArg (right m n)
    change ((meridian s.normalCircle 1)^(1:ℤ),1)=_
    rw [zpow_one]
  have cleaf : Commute leaf₁ μ₀ := by
    rw [base]; apply Commute.map
    exact Prod.commute_iff.mpr ⟨EvenMeridianMark.leaf_commutes s T,Commute.one_right _⟩
  have outK := PhysicalRimAxis.longitude_out N l₁ zero infinite
  have result := PhysicalRimAxis.four_kernel m n inj knot f faithful w₁ x x (l₁,1)
    away away outK χ mu null sl central cleaf (OddInitialTest.intersection r x (OddInitialTest.probe_out r hr))
  have pages := marked_pages c s D T h up lo x₀ θ a b hu hv ha hb x
  rw [←preferred] at pages
  have word : ρ₁ z=left m n (f x)*leaf₁*left m n (f x)*leaf₁⁻¹ := by
    change ρ₁ (_*_)=_
    refine ((ρ₁).map_mul _ _).trans ((congrArg₂ (·*·) pages.1 pages.2).trans ?_)
    change _*MulAut.conj leaf₁ (left m n ((ref).symm (onLoops s₀ q₀ (mapBasedLoops lo λ₀ x))))=_
    rw [same,MulAut.conj_apply]
    change (left m n (f x))*(leaf₁*(left m n (f x))*leaf₁⁻¹)=_
    simp only [mul_assoc]
  have ker : fixingSubgroup _ (tr.axis (ρ₁ z))=Subgroup.zpowers μ₀ := by rw [word]; exact result
  have hyp : tr.IsHyperbolic (ρ₁ z) := by
    rw [word]; exact (PhysicalRimAxis.four m n inj knot (l₁,1) _ _ outK away away).2
  obtain ⟨ψ,leftEq,_,_⟩ := SuccessorCharacter.extend_character c s χ η mu hn positive
  have twist : IsConj μ₀ fiber := base ▸ (MeridianClass.successor c s D T h θ a (hu x₀)).symm
  have commute : Commute fiber (ρ₁ z) := (MeridianClass.commutes (D₁).boundary q₀ z).symm.map (firstMark).toMonoidHom
  have fixed : ∃ v : tr.V, μ₀ • v=v := by
    let e := Segment.baseDart m n inj knot
    refine ⟨tr.src e,MulAction.mem_stabilizer_iff.mp ?_⟩
    rw [Segment.source_stabilizer]
    exact ⟨_,rfl⟩
  exact PhysicalRimAxis.signed_generator tr hyp ker twist commute fixed ψ ((leftEq _).trans mu)


/-- The entire exceptional edge, rewhiskered with the physical product disk,
has the original positive meridian and the unwhiskered exceptional slope. -/
def ExactEdge : Prop :=
  ∀ z, V₁ (mβ z)=μ₀^z.1.toAdd*(left m n (f w₂))^z.2.toAdd

theorem second_edge (positive : fiber=μ₀)
    (edges : OddAxisMarking.EdgeData r p A arcs o v c s D T h θ a hu c₂ s₂ h₂ φ a₂) :
    ExactEdge r p A arcs o v c s D T h θ a hu c₂ s₂ h₂ φ a₂ := by
  have hm : V₁ (TorusCoordinates.meridian mβ)=μ₀ := by
    change V₁ (mβ (.ofAdd 1,1))=_
    rw [edges.2.2.1]
    change firstMark ((oldMark c₂ s₂ D₁ h₂ φ a₂) (oldMeridian c₂ s₂))=_
    rw [VerticalMeridian.oldMark_meridian]
    exact positive
  have hs : V₁ (TorusCoordinates.slope mβ)=left m n (f w₂) := edges.2.2.2.1
  intro z
  rw [TorusCoordinates.coordinates,map_mul,map_zpow,map_zpow,hm,hs]

end EmbeddedSurfaces.Geometry.Seed.OddFirstFiber
#print axioms EmbeddedSurfaces.Geometry.Seed.OddFirstFiber.exact_mark
#print axioms EmbeddedSurfaces.Geometry.Seed.OddFirstFiber.second_edge
