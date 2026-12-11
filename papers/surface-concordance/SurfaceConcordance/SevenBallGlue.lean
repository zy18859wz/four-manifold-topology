import SurfaceConcordance.SevenBallOrientation

/-! Gluing the smooth exteriors along a reflected rim. Smoothness is
required of the actual inclusions. Total functions have arbitrary values
on the removed disks and are only used off their closed images. -/
noncomputable section
namespace SurfaceConcordance
open Set Filter Topology Geometric Manifold Exterior Sum.Glue
open scoped Manifold ContDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace GraphBuild.Stabilize
def FirstReflection (ψ : Rim ≃ₜ Rim) : Prop :=
  ∀ r i, (ψ r).val i = if i = 0 then -r.val i else r.val i

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) Y] [ChartedSpace (Euc 4) W]

def ExteriorMap (D : Disks 4 Unit X) (q : D.remains → W) (j : X → W) : Prop :=
  ∀ x, ∀ hx : x ∉ range (D.e ()),
    j x = q ⟨x,outside_remains D hx⟩ ∧ IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x

/-- At a rim point the inclusion must be the restriction of a smooth
local diffeomorphism. Only its germ on the closed exterior is prescribed. -/
def SmoothClosedSide (D : Disks 4 Unit X) (q : D.remains → W) : Prop :=
  ∀ x : D.remains, ∃ h : X → W, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ h x.val ∧
    ∀ᶠ y in 𝓝 x, q y = h y.val

theorem ExteriorMap.inj {D : Disks 4 Unit X} {q : D.remains → W} {j : X → W}
    (m : ExteriorMap D q j) (hq : Function.Injective q) :
    InjOn j (range (D.e ()))ᶜ := by
  intro x hx y hy e
  rw [(m x hx).1,(m y hy).1] at e
  exact congrArg Subtype.val (hq e)

theorem ExteriorMap.open_image {D : Disks 4 Unit X} {q : D.remains → W} {j : X → W}
    (m : ExteriorMap D q j) {U : Set X} (op : IsOpen U) (sub : U ⊆ (range (D.e ()))ᶜ) :
    IsOpen (j '' U) := by
  have h : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ j U := fun x => (m x (sub x.property)).2
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  rw [← h.isLocalHomeomorphOn.map_nhds_eq hx]
  exact Filter.image_mem_map (op.mem_nhds hx)

theorem disjoint_exteriors {D : Disks 4 Unit X} {T : Disks 4 Unit Y} {ψ : Rim ≃ₜ Rim}
    (G : Six.Step W D T ψ) {i : X → W} {j : Y → W} (l : ExteriorMap D G.base i)
    (r : ExteriorMap T (G.limb ()) j) :
    Disjoint (i '' (range (D.e ()))ᶜ) (j '' (range (T.e ()))ᶜ) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  rw [(r y hy).1,(l x hx).1] at e
  obtain ⟨t,eq,_⟩ := (G.seam () _ _).mp e.symm
  exact hx ⟨rim (ψ t),congrArg Subtype.val eq⟩

end GraphBuild.Stabilize
open GraphBuild.Stabilize

/-- Lee, Introduction to Smooth Manifolds, 2nd ed., Theorem 9.29 and
Example 9.31. The chart changes across a reflected rim preserve the
orientation, as the normal and rim maps both reverse orientation. -/
axiom External.oriented_reflected_sum {X Y : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (Euc 4) Y] [IsManifold (𝓡 4) ∞ Y]
    (o : OrientedAtlas 4 X) (p : OrientedAtlas 4 Y)
    (D : Disks 4 Unit X) (T : Disks 4 Unit Y) (d : Positive o (D.e ())) (t : Positive p (T.e ())) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (Euc 4) W),
      T2Space W ∧ SecondCountableTopology W ∧ CompactSpace W ∧ ConnectedSpace W ∧
      IsManifold (𝓡 4) ∞ W ∧ Nonempty (OrientedAtlas 4 W) ∧
      ∃ (ψ : Rim ≃ₜ Rim) (G : Six.Step W D T ψ) (i : X → W) (j : Y → W),
        FirstReflection ψ ∧ ExteriorMap D G.base i ∧ ExteriorMap T (G.limb ()) j ∧
        SmoothClosedSide D G.base ∧ SmoothClosedSide T (G.limb ())
end SurfaceConcordance
