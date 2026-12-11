import SurfaceConcordance.EightUniformCharacter
import SurfaceConcordance.EightUniformTransport

/-! Agreement for the specific retained points and paths, including
uniqueness of the carried embedding independently of the partner. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false
variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (Euc 4) Z]
    {k : ℕ} {P : Fin k → Type} [∀ i,TopologicalSpace (P i)]
    {B : ∀ i,Disks 4 Unit (P i)} {φ : Fin k → Rim ≃ₜ Rim}
    {W : Type} [TopologicalSpace W] [ChartedSpace (Euc 4) W]
variable {E : Type} [TopologicalSpace E] {p : C(E,Z)} {c d : C(W,Z)}

theorem kept_unique (H : History Z k P B φ W) {z : Z} {u v : W}
    (hu : H.Keeps z u) (hv : H.Keeps z v) : u = v := by
  induction H with
  | refl => exact (show u = z from hu).trans (show v = z from hv).symm
  | attach o prev b pos D disk G j agrees smooth ih =>
    obtain ⟨x,hx,rfl⟩ := hu
    obtain ⟨y,hy,rfl⟩ := hv
    exact congrArg G.base (Subtype.ext (ih hx hy))

theorem kept_restored (H : History Z k P B φ W) (hc : H.Retracts c)
    {z : Z} {u : W} (hu : H.Keeps z u) : c u = z := by
  obtain ⟨F,fix⟩ := H.retracts_homotopic hc hc
  exact (F.apply_zero u).symm.trans (fix 0 z u hu)

/-- The image of a path under the retained inclusion is allowed to be
presented pointwise. Its full monodromy, including for non-loops, is
computed on the same starting and finishing sheets as downstairs. -/
theorem retained_path (H : History Z k P B φ W) (hc : H.Retracts c)
    (cov : IsCoveringMap p) {x y : W} (a : Path x y)
    (b : Path (c x) (c y)) (kept : ∀ t,H.Keeps (b t) (a t))
    (e : ↥((forget p c) ⁻¹' {x})) :
    cov.monodromy (Path.Homotopic.Quotient.mk b) (fiberIso p c x e) =
      fiberIso p c y ((pull_cover p c cov).monodromy (Path.Homotopic.Quotient.mk a) e) := by
  have eq : a.map c.continuous = b := Path.ext (funext fun t => H.kept_restored hc (kept t))
  rw [← eq]
  exact path_transport cov a e

/-- For two collapse choices, one isomorphism identifies the transported
lifts of all admissible embeddings, including the literal chosen sheets. -/
theorem canonical_on_surfaces (H : History Z k P B φ W) (cov : IsCoveringMap p)
    (hc : H.Retracts c) (hd : H.Retracts d)
    [ChartedSpace (Euc 4) (Pull p c)] [ChartedSpace (Euc 4) (Pull p d)]
    (dc : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (forget p c))
    (dd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (forget p d)) :
    ∃ j : Diffeomorph (𝓡 4) (𝓡 4) (Pull p c) (Pull p d) ∞,
      (∀ x,forget p d (j x) = forget p c x) ∧
      ∀ (ι : Type) (S : ι → Type) [∀ i,TopologicalSpace (S i)]
        [∀ i,ChartedSpace (Euc 2) (S i)] [∀ i,IsManifold (𝓡 2) ∞ (S i)]
        (a : ∀ i,S i → Z) (g : ∀ i,S i → W), H.Admits a g →
        ∀ i x (u : E) (y : Pull p c),
          y.val = (u,g i x) → (j y).val = (u,g i x) := by
  obtain ⟨j,over,agree⟩ := H.canonical cov hc hd dc dd
  refine ⟨j,over,?_⟩
  intro ι S ts cs ms a g ad i x u y ey
  have kept : H.Keeps (a i x) y.val.2 := by rw [ey]; exact H.keeps_admitted ad _ _
  exact (agree y _ kept).trans ey

end SurfaceConcordance.Sum.Glue.Six.History
