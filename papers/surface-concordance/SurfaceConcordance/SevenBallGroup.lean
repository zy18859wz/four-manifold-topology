import SurfaceConcordance.SevenBallRegion

/-! The actual image of the old surface in the first stabilized manifold.
The ball misses its whole zero slice. The old isomorphism therefore computes
the induced map on every surface loop at the prescribed basepoint. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Set Geometric Manifold Exterior Sum.Glue Band Band.Family Separation
open scoped Manifold ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] productAtlas sphereAtlas sphereManifold

variable {P W S : Type} [TopologicalSpace P] [ChartedSpace (Euc 3) P]
    [T2Space P] [PathConnectedSpace P]
    [TopologicalSpace W] [ChartedSpace (Euc 4) W] [TopologicalSpace S]
    {D : Disks 4 Unit (P × Ang)} {T : Disks 4 Unit PairSpace} {ψ : Rim4 ≃ₜ Rim4}
    {i : P × Ang → W}

theorem old_group (G : Six.Step W D T ψ) (eD : Extension D) (eT : Extension T)
    (l : ExteriorMap D G.base i)
    (av : ∀ z ∈ range (D.e ()), z.2 ∉ closedArc)
    (f : C(S,P)) (v : S) (old : C(S,W)) (eqo : ∀ y, old y = i (f y,0))
    (pi : Function.Injective (surfaceHom (zero f) v (Path.refl _)))
    (bad : ¬ (baseGroup (zero f) v).Normal) :
    Function.Injective (FundamentalGroup.map old v) ∧
      (FundamentalGroup.map old v).range ≠ ⊤ ∧ ¬ (FundamentalGroup.map old v).range.Normal := by
  have off : range (zero f) ⊆ (range (D.e ()))ᶜ := by
    rintro _ ⟨y,rfl⟩ h
    exact av _ h (arc_contains short_arc.2.1)
  have eq (y) : i (zero f y) = old y := (eqo y).symm
  obtain ⟨φ,h⟩ := old_loop_iso G eD eT l (range (zero f)) off (mem_range_self v) (eq v)
  have comp := h.surface (g:=old) (Subset.refl _) eq
  rw [map_at_refl old v] at comp
  have inj : Function.Injective (FundamentalGroup.map old v) := by
    rw [comp]
    exact φ.injective.comp pi
  have sub := h.subgroup (g:=old) (Subset.refl _) eq
  unfold surfaceImage at sub
  rw [map_at_refl old v] at sub
  have nn : ¬ (FundamentalGroup.map old v).range.Normal := by
    intro normal
    have pull := normal.comap φ.toMonoidHom
    rw [sub,Subgroup.comap_map_eq_self_of_injective
      (show Function.Injective φ.toMonoidHom from φ.injective)] at pull
    exact bad pull
  exact ⟨inj,fun top => nn (top.symm ▸ Subgroup.normal_top),nn⟩

end SurfaceConcordance.GraphBuild.Stabilize
