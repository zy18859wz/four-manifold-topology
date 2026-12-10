import MarkedOddState
import OddGeometricAxis
import OddDiskTorsion
import OddPhysicalReflection
import ActualOddEdgeMarking
import OddFirstSmooth

/-! The signed push-off of the first odd smooth curve in one geometric seed. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 6000
set_option maxHeartbeats 9000000
namespace EmbeddedSurfaces.Geometry.Seed.MarkedOddFirstRigidity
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
    (facts : EvenReflectKnot.LocalFacts s) : SurgerySpan.KnotDatum (EvenGeometricReflection.leafMark s (centerCharacter T) (center_positive T)) where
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

theorem realized (hr : 0<r) (d : ℝ) (hd : 0<d) (initial : ∀ i, orderOf (longitude (ts i))=0)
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
        SuccessorCharacter.Normalized (Boundary.meridian B₂.boundary q₀) (onLoops (B₂.unitSection (.const _ 1)) q₀) True ∧
        ((∀ i, IsMulTorsionFree (DiskAssembly.knotGroup arcs ss i)) →
          IsMulTorsionFree (Loops _ (s.normalCircle 1)) → IsMulTorsionFree (Loops _ (s₂.normalCircle 1)) → 
          IsMulTorsionFree (Loops _ ((B₂.unitSection (.const _ 1)) q₀))) ∧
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
            OddGeometricAxis.AxisAt r p A arcs o₀ fourSphereOrientation c s D K₁ h 1 a hu c₂ s₂ K₂ h₂ 1 a₂ hu₂ z ∧
            (EvenReflectKnot.LocalFacts s → EvenReflectKnot.LocalFacts s₂ →
              CurveRecovery.reflectsCyclicConjugates (onLoops (B₂.unitSection (.const _ 1)) q₀) z ∧
              MarkedTreePull.Axis (Boundary.meridian B₂.boundary q₀) (onLoops (B₂.unitSection (.const _ 1)) q₀ z) ∧
              ((∀ i, IsMulTorsionFree (DiskAssembly.knotGroup arcs ss i)) →
                PowerTransport.Clean (Boundary.meridian B₂.boundary q₀) (onLoops (B₂.unitSection (.const _ 1)) q₀ z))) := by
  obtain ⟨D,fwd,rev,M,M₂,a,hu,a₂,hu₂,mark,edges,edge,⟨χ,pos,hf,null,sl,cyc⟩,inject,fwd₂,rev₂⟩ :=
    ActualOddEdgeMarking.with_initial r p A arcs ss ts k s T k₂ s₂ T₂ hr initial vertical exceptional
  obtain ⟨norm,tf⟩ := MarkedOddState.status r p A arcs o₀ fourSphereOrientation _ s D K₁ _ 1 a hu _ s₂ K₂ _ 1 a₂ hu₂
    mark edges χ pos null sl cyc (centerCharacter T) (center_positive T) (longitude_null T) ((centerEquiv T).isCyclic.mpr inferInstance)
    (centerCharacter T₂) (center_positive T₂) (longitude_null T₂) ((centerEquiv T₂).isCyclic.mpr inferInstance) ss ts
  obtain ⟨C,emb,away,connected,w,signed⟩ := OddFirstSmooth.first r d hd
  refine ⟨D,fwd,rev,M,M₂,a,hu,a₂,hu₂,mark,edges,norm,tf,inject,fwd₂,rev₂,C,emb,away,connected,w,signed,?_⟩
  rw [signed]
  constructor
  · apply OddGeometricAxis.axis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mark edges
      (centerCharacter T) (center_positive T) (centerCharacter T₂) (center_positive T₂) (longitude_null T)
    · exact ((BasedDiskGroup.toCenter s).orderOf_eq _).trans vertical
    · exact longitude_null T₂
    · exact ((BasedDiskGroup.toCenter s₂).orderOf_eq _).trans exceptional
  · intro k₁ k₂
    obtain ⟨reflect,kernel,clean⟩ := OddPhysicalReflection.physical r p A arcs o₀ fourSphereOrientation _ s D K₁ _ 1 a hu _ s₂ K₂ _ 1 a₂ hu₂ hr mark edge
      χ pos hf null sl cyc (centerCharacter T) (center_positive T) (datum s T vertical k₁) rfl
      (centerCharacter T₂) (center_positive T₂) (datum s₂ T₂ exceptional k₂) rfl
    exact ⟨reflect,kernel,fun tf => clean (OddDiskTorsion.torsion_free r p A arcs o₀ fourSphereOrientation _ s D
      (TubeBlock.aligned (F:=pre) M.chart M.onto D fwd rev s) 1 a ss ts tf)⟩

end EmbeddedSurfaces.Geometry.Seed.MarkedOddFirstRigidity
#print axioms EmbeddedSurfaces.Geometry.Seed.MarkedOddFirstRigidity.realized
