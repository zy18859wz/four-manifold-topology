import SurfaceConcordance.InsertGeneric

/-! Relative transversality for a based homotopy of ordinary smooth maps,
followed by the actual unequal-lift bordism calculation. -/
noncomputable section
namespace SurfaceConcordance
open Geometric FamilyLocus
open scoped Manifold ContDiff

/-- Relative, synchronized two-point multijet theorem, with a single basepoint
fixed over the parameter and with the given transverse maps on the end faces.
All dimensions of the spatial source and target are arbitrary. -/
axiom External.based_pair_family {n m : ℕ} {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace (Euc n) M] [ChartedSpace (Euc m) N]
    [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 m) ∞ N] [T2Space M] [T2Space N]
    [SecondCountableTopology M] [SecondCountableTopology N] [CompactSpace M]
    (x : M) (a b : C(M,N × I)) (a₀ : ContMDiff (𝓡 n) (cyl m) ∞ a)
    (b₀ : ContMDiff (𝓡 n) (cyl m) ∞ b)
    (ai : ∀ z, 0 < (a z).2 ∧ (a z).2 < 1) (bi : ∀ z, 0 < (b z).2 ∧ (b z).2 < 1)
    (ar : ∀ z : OrderedDouble a, NormalSurjective ((𝓡 n).prod (𝓡 n)) (cyl m)
      (a ∘ Prod.fst) (a ∘ Prod.snd) z.val)
    (br : ∀ z : OrderedDouble b, NormalSurjective ((𝓡 n).prod (𝓡 n)) (cyl m)
      (b ∘ Prod.fst) (b ∘ Prod.snd) z.val)
    (same : b x = a x)
    (rel : (ContinuousMap.fst.comp a).HomotopicRel (ContinuousMap.fst.comp b) {x}) :
    ∃ H : C(I × M,N × I), slice H 0 = a ∧ slice H 1 = b ∧
      (∀ r, H (r,x) = a x) ∧ (∀ z, 0 < (H z).2 ∧ (H z).2 < 1) ∧
      ContMDiff ((𝓡∂ 1).prod (𝓡 n)) (cyl m) ∞ H ∧
      ∀ z : I × M × M, z.2.1 ≠ z.2.2 → H (z.1,z.2.1) = H (z.1,z.2.2) →
        0 < z.1 → z.1 < 1 → NormalSurjective ((𝓡∂ 1).prod ((𝓡 n).prod (𝓡 n))) (cyl m)
          (fun w => H (w.1,w.2.1)) (fun w => H (w.1,w.2.2)) z

end SurfaceConcordance
end
noncomputable section
namespace SurfaceConcordance.Sphere
open Set Topology Geometric FamilyLocus FamilyParity SpatialCount CircleCount
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T]
    [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 3) ∞ T]

variable [T2Space T] [T2Space X] [CompactSpace T] [PathConnectedSpace E]
    (p : C(E,X)) (v : E) (hp : IsCoveringMap (p : E → X))
    (H : C(I × T,X × I)) (L : C(I × T,E)) (proj : ∀ z, p (L z) = (H z).1)
    (a : Regular (slice H 0)) (b : Regular (slice H 1))

theorem parity_family
    (hi : ∀ z, 0 < (H z).2 ∧ (H z).2 < 1)
    (sm : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (cyl 4) ∞ H)
    (tr : ∀ z : I × T × T, z.2.1 ≠ z.2.2 → H (z.1,z.2.1) = H (z.1,z.2.2) →
      0 < z.1 → z.1 < 1 → NormalSurjective ((𝓡∂ 1).prod twoModel) (cyl 4)
        (fun w => H (w.1,w.2.1)) (fun w => H (w.1,w.2.2)) z) :
    parity _ p v (slice L 0) a hp (fun z => proj (0,z)) =
      parity _ p v (slice L 1) b hp (fun z => proj (1,z)) := by
  let _ := covered_hausdorff hp
  let _ := chart_locallyPathConnected (M:=X) (𝓡 4)
  let _ := sphere_lc _ a (slice L 0)
  let _ := sphere_lc _ b (slice L 1)
  have man : SurfaceBoundary (different H L) {z | z.val.1 = 0 ∨ z.val.1 = 1} := by
    let U := {z : I × T × T | L (z.1,z.2.1) ≠ L (z.1,z.2.2)}
    have hu : IsOpen U := isOpen_ne_fun
      (L.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      (L.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    have hs₁ : ContMDiff ((𝓡∂ 1).prod twoModel) ((𝓡∂ 1).prod (𝓡 3)) ∞
        (fun z : I × T × T => (z.1,z.2.1)) := by
      unfold twoModel
      exact contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)
    have hs₂ : ContMDiff ((𝓡∂ 1).prod twoModel) ((𝓡∂ 1).prod (𝓡 3)) ∞
        (fun z : I × T × T => (z.1,z.2.2)) := by
      unfold twoModel
      exact contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)
    apply External.transverse_surface twoModel (cyl 4)
      (fun w => H (w.1,w.2.1)) (fun w => H (w.1,w.2.2)) U hu
      (sm.comp hs₁) (sm.comp hs₂) paired_dimension
    · exact fun z _ _ => ⟨BoundarylessManifold.isInteriorPoint,cylInterior _ (hi _)⟩
    · exact fun z ne eq => tr z (fun h => ne (congrArg (fun u => L (z.1,u)) h)) eq
    · intro z ne eq face
      have reg : Regular (slice H z.1) := face.elim (fun hr => hr ▸ a) (fun hr => hr ▸ b)
      exact reg.2.2 ⟨z.2,fun h => ne (congrArg (fun u => L (z.1,u)) h),eq⟩
  exact qGeneric_eq surfaceFundamentalClass p v hp H L proj man
    (fun D => sphere_circle _ a p v hp (slice L 0) (fun z => proj (0,z)) D)
    (fun D => sphere_circle _ b p v hp (slice L 1) (fun z => proj (1,z)) D)

end SurfaceConcordance.Sphere
