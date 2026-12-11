import SurfaceConcordance.EightSphere
noncomputable section
namespace SurfaceConcordance
open Set Filter Topology Geometric Manifold Exterior Sum.Glue Sum.Glue.Six SmoothInterior
open Band Band.Family GraphBuild.Stabilize Handle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold round_connected
set_option Elab.async false
namespace CompactExample
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [ChartedSpace (EuclideanHalfSpace 4) Z] [IsManifold (𝓡∂ 4) ∞ Z] [ConnectedSpace Z] [CompactSpace Z]
local notation "Z₀" => space (𝓡∂ 4) Z
local notation "ιZ" => SmoothInterior.inclusion (𝓡∂ 4) Z
local instance halfchartsZ : ChartedSpace (Euc 4) Z₀ := euclidean (𝓡∂ 4) Z
local instance halfsmoothZ : IsManifold (𝓡 4) ∞ Z₀ := manifold (𝓡∂ 4) Z
local instance halfconnZ : ConnectedSpace Z₀ := interiorConnected (𝓡∂ 4)
variable {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [ConnectedSpace W] [CompactSpace W]
local notation "W₀" => space (𝓡∂ 4) W
local notation "ιW" => SmoothInterior.inclusion (𝓡∂ 4) W
local instance halfchartsW : ChartedSpace (Euc 4) W₀ := euclidean (𝓡∂ 4) W
local instance halfsmoothW : IsManifold (𝓡 4) ∞ W₀ := manifold (𝓡∂ 4) W
local instance halfconnW : ConnectedSpace W₀ := interiorConnected (𝓡∂ 4)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Euc 4) Y]

/-- The same gluing, on the compact spaces and on their actual open
interiors. The old boundary has its inherited smooth germs. -/
def BoundarySum (D : Disks 4 Unit Z₀) (T : Disks 4 Unit Y)
    (ψ : Rim4 ≃ₜ Rim4) (G : Step W₀ D T ψ) : Prop :=
  ∃ (A : Disks 4 Unit Z) (F : Step W A T ψ),
    (∀ z,A.e () z = (D.e () z).val) ∧
    (∀ x : D.remains,∃ y : A.remains,y.val = x.val.val ∧ F.base y = (G.base x).val) ∧
    (∀ y,F.limb () y = (G.limb () y).val) ∧
    (∀ x : A.remains,x.val ∈ (𝓡∂ 4).boundary Z →
      F.base x ∈ (𝓡∂ 4).boundary W ∧ ∃ f : Z → W,
        IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x.val ∧ ∀ᶠ y in 𝓝 x,F.base y = f y.val)

variable (W) in
def Attached (D : Disks 4 Unit Z₀) (T : Disks 4 Unit Y) : Prop :=
  ((𝓡∂ 4).boundary W).Nonempty ∧ Nonempty (InteriorOrientation (𝓡∂ 4) W) ∧
  ∃ (ψ : Rim4 ≃ₜ Rim4) (G : Step W₀ D T ψ) (i : Z₀ → W₀) (j : Y → W₀),
    FirstReflection ψ ∧ ExteriorMap D G.base i ∧ ExteriorMap T (G.limb ()) j ∧
    SmoothClosedSide D G.base ∧ SmoothClosedSide T (G.limb ()) ∧ BoundarySum (W:=W) (Z:=Z) D T ψ G
end CompactExample
open CompactExample

/-- Lee, Introduction to Smooth Manifolds, 2nd ed., Thm 9.29,
Exercise 9.30 and Example 9.31 applied only on the two new rim components. -/
axiom External.boundary_reflected_sum {Z Y : Type}
    [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [CompactSpace Z] [ConnectedSpace Z] [ChartedSpace (EuclideanHalfSpace 4) Z]
    [IsManifold (𝓡∂ 4) ∞ Z]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (Euc 4) Y] [IsManifold (𝓡 4) ∞ Y]
    (bd : ((𝓡∂ 4).boundary Z).Nonempty)
    (o : InteriorOrientation (𝓡∂ 4) Z) (p : OrientedAtlas 4 Y)
    (D : Disks 4 Unit (space (𝓡∂ 4) Z)) (T : Disks 4 Unit Y)
    (d : letI := euclidean (𝓡∂ 4) Z; Positive o (D.e ())) (t : Positive p (T.e ())) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : T2Space W) (_ : SecondCountableTopology W) (_ : CompactSpace W) (_ : ConnectedSpace W)
      (_ : IsManifold (𝓡∂ 4) ∞ W), Attached (Z:=Z) W D T
end SurfaceConcordance
