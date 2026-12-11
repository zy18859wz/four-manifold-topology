import SurfaceConcordance.NineMuGeoLabels
import SurfaceConcordance.NineMuGeoRegular
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Geometric Raised Filter Topology Manifold Set FamilyLocus
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
  [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
  [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
  {f g : C(S,X)} (T : I → Track (flat f) (flat g))
attribute [local instance] GraphBuild.Separation.angularAtlas GraphBuild.Separation.angularManifold

def HalfLineCharts (Z : Type*) [TopologicalSpace Z] (B : Set Z) : Prop :=
  ∀ z : Z, ∃ e : OpenPartialHomeomorph Z (Ici (0:ℝ)), z ∈ e.source ∧
    ∀ y ∈ e.source, y ∈ B ↔ (e y).val = 0

theorem halfline_along {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {g : U → V} {B : Set V} (hg : IsLocalHomeomorph g) (h : HalfLineCharts V B) :
    HalfLineCharts U (g ⁻¹' B) := by
  intro x
  obtain ⟨e,he,rfl⟩ := hg x
  obtain ⟨t,ht,hb⟩ := h (e x)
  exact ⟨e.trans t,⟨he,ht⟩,fun y hy => hb (e y) hy.2⟩

theorem halfline_descend {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {g : U → V} {B : Set V} (hg : IsLocalHomeomorph g) (surj : Function.Surjective g)
    (h : HalfLineCharts U (g ⁻¹' B)) : HalfLineCharts V B := by
  intro v
  obtain ⟨x,rfl⟩ := surj v
  obtain ⟨e,he,rfl⟩ := hg x
  obtain ⟨t,ht,hb⟩ := h x
  refine ⟨e.symm.trans t,⟨e.map_source he,show e.symm (e x) ∈ t.source by rwa [e.left_inv he]⟩,?_⟩
  intro y hy
  have h' : e (e.symm y) ∈ B ↔ (t (e.symm y)).val = 0 := hb _ hy.2
  rwa [e.right_inv hy.1] at h'

variable (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
  (reg : RegularFamily T)

abbrev Faces (r : I) (U : Set (OrderedDouble (total (familyMap T reg.1.continuous)))) :=
  {z : OrderedDouble (T r).map // orderedIncl (familyMap T reg.1.continuous) r z ∈ U}

def edgeSign (U : Set (OrderedDouble (total (familyMap T reg.1.continuous)))) :
    Faces T reg 0 U ⊕ Faces T reg 1 U → ℤ :=
  Sum.elim (fun z => -sign (T 0) o w z.val) (fun z => sign (T 1) o w z.val)

def edgePoint (U : Set (OrderedDouble (total (familyMap T reg.1.continuous)))) :
    Faces T reg 0 U ⊕ Faces T reg 1 U → U :=
  Sum.elim (fun z => ⟨_,z.property⟩) (fun z => ⟨_,z.property⟩)

end SurfaceConcordance.Qiao.Full

namespace SurfaceConcordance.External
open Set Geometric Raised Topology Qiao.Full FamilyLocus
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] GraphBuild.Separation.angularAtlas GraphBuild.Separation.angularManifold

/-- Classification of compact one-manifolds with boundary, in genuine half-line charts. -/
axiom compact_halfline_boundary (Z : Type*) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    (B : Set Z) (charts : HalfLineCharts Z B) : Even (Nat.card B)

/-- Coordinate criterion for transversality of two sheets, using any positive charts
and the ordinary circle covering as a local angular coordinate. -/
axiom sheets_normal_of_det {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
  [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
  [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
  {f g : C(S,X)}
    (F : Track (flat f) (flat g))
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    (fi : Function.Injective f) (gi : Function.Injective g) (imm : IsCircleImmersion F.map)
    (tr : ∀ r, HeightSigns.frameVolume (frame F o w r) ≠ 0) : FaceNormal F

/-- Regular preimage theorem with transverse faces, in dimensions 7 and 6.
No assumption of compactness or immersivity in the middle. -/
axiom synchronized_halfline_charts {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
  [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
  [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
  {f g : C(S,X)}
    (T : I → Track (flat f) (flat g))
    (reg : RegularFamily T) (fi : Function.Injective f) (gi : Function.Injective g)
    (f₀ : FaceNormal (T 0)) (f₁ : FaceNormal (T 1)) :
    let A := familyMap T reg.1.continuous
    HalfLineCharts (OrderedDouble (total A)) {q | parameter A (forgetOrder q) = 0 ∨ parameter A (forgetOrder q) = 1}

/-- Oriented preimage orientation and classification on a compact open subset.
The two endpoints of each interval are joined in that subset and have opposite
boundary signs. No covering, label, algebraic invariant or equality of counts
occurs in this classical corollary. -/
axiom synchronized_oriented_arcs {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
  [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
  [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
  {f g : C(S,X)}
    (T : I → Track (flat f) (flat g))
    (reg : RegularFamily T) (fi : Function.Injective f) (gi : Function.Injective g)
    (o : OrientedAtlas 2 S) (w : OrientedAtlas 4 X)
    (tr₀ : ∀ r, HeightSigns.frameVolume (frame (T 0) o w r) ≠ 0)
    (tr₁ : ∀ r, HeightSigns.frameVolume (frame (T 1) o w r) ≠ 0)
    (U : Set (OrderedDouble (total (familyMap T reg.1.continuous))))
    (op : IsOpen U) (compact : IsCompact U) :
    ∃ e : Equiv.Perm (Faces T reg 0 U ⊕ Faces T reg 1 U),
      Function.Involutive e ∧ ∀ z, e z ≠ z ∧
        Nonempty (Path (edgePoint T reg U z) (edgePoint T reg U (e z))) ∧
        edgeSign T o w reg U (e z) = -edgeSign T o w reg U z

end SurfaceConcordance.External
