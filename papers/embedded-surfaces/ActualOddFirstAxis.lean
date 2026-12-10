import OddGeometricAxis
import ActualOddFirstMarking
import OddFirstSmooth

/-! The signed push-off of the first odd smooth curve in one geometric seed. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 6000
set_option maxHeartbeats 9000000
namespace EmbeddedSurfaces.Geometry.Seed.ActualOddFirstAxis
open OddVertical PageCover Rim.KnotAbelianization Rim.Cutoff Amalgam Rim Rim.NormalUpdate Rim.RoofStep RimIncidence PageBoundary ProductMarking
open PhysicalVerticalMarks MarkedAnnulusPaths VerticalSourceCore
attribute [local irreducible] ProductMarking.actual DiskWhiskers.base Horizontal.base Seed.surface Seed.level Seed.profile


variable (r : ℕ) (p : StandardSphere 4) (A : Euclid 4 ≃L[ℝ] Puncture.Four)
variable (arcs : Fin (2*r+1) → LongArc) (ss : ∀ i, Cutoff (arcs i)) (ts : ∀ i, FramedTube (ss i))
variable (k : LongArc) (s : Cutoff k) (T : FramedTube s) (k₂ : LongArc) (s₂ : Cutoff k₂) (T₂ : FramedTube s₂)
local notation "g₀" => 2*r+1
local notation "o₀" => integralOrientation g₀ (by omega)
local notation "pre" => preliminarySurface r p A arcs o₀ fourSphereOrientation
local notation "up" => Horizontal.upper g₀
local notation "x₀" => south g₀
local notation "q₀" => up x₀
local notation "K₁" => preferred T
local notation "K₂" => preferred T₂
local notation "β" => OddProductDisk.circuit r

/-- A physical first nonseparating smooth circle for the same actual odd seed
has the marked product-of-longitudes word and a root-free hyperbolic push-off
of translation length two on the outer segment tree. -/
theorem realized (d : ℝ) (hd : 0<d) (initial : ∀ i, orderOf (longitude (ts i))=0)
    (vertical : orderOf (longitude T)=0) (exceptional : orderOf (longitude T₂)=0) :
    ∃ (D : ProductTube (DiskHistory.preliminary p A arcs))
      (fwd : ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ D.chart)
      (rev : ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ D.chart.symm D.chart.target)
      (M : Realization (strip (show 0<g₀ by omega) 0 reverseAngle) s.d)
      (M₂ : Realization (strip (show 0<g₀ by omega) (VerticalAnnuli.second r) oddAngle) s₂.d),
      let c := TubeBlock.coordinates (F:=pre) M.chart M.onto D fwd rev s
      let h := TubeBlock.aligned (F:=pre) M.chart M.onto D fwd rev s
      let B₁ := nextTube c s D K₁ h
      let reg := nextTube_smooth c s D K₁ h fwd rev
      let c₂ := TubeBlock.coordinates (F:=c.replacement k) M₂.chart M₂.onto B₁ reg.1 reg.2 s₂
      let h₂ := TubeBlock.aligned (F:=c.replacement k) M₂.chart M₂.onto B₁ reg.1 reg.2 s₂
      let B₂ := nextTube c₂ s₂ B₁ K₂ h₂
      ∃ (a : Path q₀ (entry c s 1)) (hu : ∀ y, up y∈access c s)
        (a₂ : Path q₀ (entry (F:=c.replacement k) c₂ s₂ 1)) (hu₂ : ∀ y, up y∈access c₂ s₂),
        OddFirstImage.CommonMarking r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu c₂ s₂ K₂ h₂ 1 a₂ hu₂ ∧
        OddAxisMarking.EdgeData r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu c₂ s₂ h₂ 1 a₂ ∧
        Injective (onLoops (B₂.unitSection (.const _ 1)) q₀) ∧
        ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ B₂.chart ∧
        ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ B₂.chart.symm B₂.chart.target ∧
        ∃ C : Realization (OddFirstSmooth.strip r) d,
          IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (CollaredCircle.smoothCore C) ∧
          q₀ ∉ C.chart.source ∧ IsPathConnected (range (CollaredCircle.smoothCore C))ᶜ ∧
          ∃ w : Path q₀ (CollaredCircle.smoothCore C 1),
            let z := toLoop (.mk w ▷ .mk (Rim.Cutoff.turn.map (CollaredCircle.smoothCore C).continuous)
              ▷ (Path.Homotopic.Quotient.mk w).symm)
            z = toLoop (.mk β) ∧
            OddGeometricAxis.AxisAt r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu c₂ s₂ K₂ h₂ 1 a₂ hu₂ z := by
  obtain ⟨D,fwd,rev,M,M₂,a,hu,a₂,hu₂,mark,edges,inject,fwd₂,rev₂⟩ :=
    ActualOddFirstMarking.realized r p A arcs ss ts k s T k₂ s₂ T₂ initial vertical exceptional
  obtain ⟨C,emb,away,connected,w,signed⟩ := OddFirstSmooth.first r d hd
  refine ⟨D,fwd,rev,M,M₂,a,hu,a₂,hu₂,mark,edges,inject,fwd₂,rev₂,C,emb,away,connected,w,signed,?_⟩
  rw [signed]
  apply OddGeometricAxis.axis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mark edges
    (centerCharacter T) (center_positive T) (centerCharacter T₂) (center_positive T₂) (longitude_null T)
  · exact ((BasedDiskGroup.toCenter s).orderOf_eq _).trans vertical
  · exact longitude_null T₂
  · exact ((BasedDiskGroup.toCenter s₂).orderOf_eq _).trans exceptional

end EmbeddedSurfaces.Geometry.Seed.ActualOddFirstAxis
#print axioms EmbeddedSurfaces.Geometry.Seed.ActualOddFirstAxis.realized
