import SurfaceConcordance.SevenFamily
import SurfaceConcordance.GlueSixSequence

/-! A single stabilization disk avoids the closed arc which contains all
members and comparison tracks, even when the family and genus vary. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Band Set Topology Geometric Manifold SmoothInterior Sum.Glue Separation
open scoped Manifold ContDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def closedArc : Set Ang := angle '' Icc (-1/4:ℝ) (1/4)

theorem arc_closed : IsClosed closedArc :=
  (isCompact_Icc.image (AddCircle.isCoveringMap_coe (1:ℝ)).continuous).isClosed

theorem arc_contains : short ⊆ closedArc := image_mono Ioo_subset_Icc_self

theorem half_off : half ∉ closedArc := by
  rintro ⟨x,hx,e⟩
  have e' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=1)
    (show x ∈ Ico (-1/4:ℝ) (-1/4+1) from ⟨hx.1,by linarith [hx.2]⟩)
    (by norm_num : (1/2:ℝ) ∈ Ico (-1/4:ℝ) (-1/4+1))).mp e
  linarith [hx.2]

variable {X : Type*} [TopologicalSpace X]
def singletonDisk (e : C(Disk,X)) (hi : Function.Injective e) : Disks 4 Unit X where
  e _ := e
  inj _ := hi
  disj _ _ ne := (ne (Subsingleton.elim _ _)).elim

theorem outside_remains (D : Disks 4 Unit X) {x : X} (hx : x ∉ range (D.e ())) :
    x ∈ D.remains := by
  intro h
  obtain ⟨i,y,_,eq⟩ := mem_iUnion.mp h
  exact hx ⟨y,eq⟩

theorem off_short {P : Type*} [TopologicalSpace P] (D : Disks 4 Unit (P × Ang))
    (avoid : ∀ p ∈ range (D.e ()), p.2 ∉ closedArc)
    {p : P × Ang} (hp : p.2 ∈ short) : p ∈ D.remains :=
  outside_remains D (fun h => avoid p h (arc_contains hp))

variable {P : Type} [TopologicalSpace P] [ChartedSpace (Euc 3) P] [IsManifold (𝓡 3) ∞ P]
    [T2Space P] [SecondCountableTopology P]
attribute [local instance] productAtlas productManifold

theorem uniform_ball (o : OrientedAtlas 4 (P × Ang)) (x : P) :
    ∃ D : Disks 4 Unit (P × Ang), Positive o (D.e ()) ∧
      D.e () (origin 4) = (x,half) ∧ IsClosedEmbedding (D.e ()) ∧
      (∀ p ∈ range (D.e ()), p.2 ∉ closedArc) ∧
      (∀ p : P × Ang, p.2 ∈ short → p ∈ D.remains) ∧ Nonempty (Extension D) := by
  let U : Set (P × Ang) := Prod.snd ⁻¹' closedArcᶜ
  obtain ⟨b,pos,center,sub⟩ := positive_ball o (arc_closed.isOpen_compl.preimage continuous_snd)
    (show (x,half) ∈ U from half_off)
  let D := singletonDisk b pos.1
  have av : ∀ p ∈ range (D.e ()), p.2 ∉ closedArc := fun _ h => sub h
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact ⟨D,pos,center,b.continuous.isClosedEmbedding pos.1,av,fun _ h => off_short D av h,
    External.disk_extension (n:=4) (by decide) (𝓡 4) D (fun _ => pos.2.1)⟩

/-- The same choice in the interior convention used by Sequence.attach. -/
theorem uniform_interior_ball (o : InteriorOrientation (𝓡 4) (P × Ang)) (x : P) :
    ∃ (b : C(Disk,space (𝓡 4) (P × Ang))) (D : Disks 4 Unit (P × Ang)),
      PositiveInterior (𝓡 4) o b ∧ (∀ z, D.e () z = (b z).val) ∧
      D.e () (origin 4) = (x,half) ∧ IsClosedEmbedding (D.e ()) ∧
      (∀ p ∈ range (D.e ()), p.2 ∉ closedArc) ∧
      ∀ p : P × Ang, p.2 ∈ short → p ∈ D.remains := by
  let W := P × Ang
  let i := SmoothInterior.inclusion (𝓡 4) W
  letI := euclidean (𝓡 4) W
  letI := manifold (𝓡 4) W
  letI : ChartedSpace (Euc 4) ((𝓡 4).interior W) := euclidean (𝓡 4) W
  letI : IsManifold (𝓡 4) ∞ ((𝓡 4).interior W) := manifold (𝓡 4) W
  let z : space (𝓡 4) W := ⟨(x,half),BoundarylessManifold.isInteriorPoint⟩
  let U : Set (space (𝓡 4) W) := (Prod.snd ∘ i) ⁻¹' closedArcᶜ
  obtain ⟨b,pos,center,sub⟩ := positive_ball o
    (arc_closed.isOpen_compl.preimage (continuous_snd.comp i.continuous)) (show z ∈ U from half_off)
  have hi : Function.Injective (i.comp b) := (openEmbedding (𝓡 4) W).injective.comp pos.1
  let D := singletonDisk _ hi
  have av : ∀ p ∈ range (D.e ()), p.2 ∉ closedArc := by
    rintro _ ⟨u,rfl⟩
    exact sub (mem_range_self u)
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact ⟨b,D,pos,fun _ => rfl,congrArg i center,(i.comp b).continuous.isClosedEmbedding hi,
    av,fun _ h => off_short D av h⟩

end SurfaceConcordance.GraphBuild.Stabilize
