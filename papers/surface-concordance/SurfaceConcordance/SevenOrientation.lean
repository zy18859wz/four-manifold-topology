import SurfaceConcordance.SevenInterior

/-! Transport a positive atlas through a diffeomorphism without changing
the smooth structure of either manifold. The transition functions agree
as functions on the whole model vector space. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology SmoothInterior Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem oriented_pullback {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X]
    [ChartedSpace (Euc n) Y] [IsManifold (𝓡 n) ∞ Y]
    (h : Diffeomorph (𝓡 n) (𝓡 n) X Y ∞) (o : OrientedAtlas n Y) :
    Nonempty (OrientedAtlas n X) := by
  let pull := h.toHomeomorph.transOpenPartialHomeomorph (Z:=Euc n)
  refine ⟨⟨pull '' o.charts,?_,?_,?_⟩⟩
  · rintro _ ⟨e,he,rfl⟩
    have m := o.compatible he
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas m).comp h.contMDiff.contMDiffOn (fun _ => id)
    · exact h.symm.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas m)
  · intro x
    obtain ⟨e,he,hx⟩ := o.covers (h x)
    exact ⟨pull e,mem_image_of_mem pull he,hx⟩
  · rintro _ ⟨e,he,rfl⟩ _ ⟨d,hd,rfl⟩ x hx hy
    have eq : (pull d) ∘ (pull e).symm = d ∘ e.symm := by
      funext u
      change d (h (h.symm (e.symm u))) = d (e.symm u)
      rw [h.apply_symm_apply]
    rw [eq]
    exact o.positive e he d hd (h x) hx hy

theorem interior_orientation {W : Type*} [TopologicalSpace W] [ChartedSpace (Euc 4) W]
    [IsManifold (𝓡 4) ∞ W] (o : OrientedAtlas 4 W) :
    Nonempty (InteriorOrientation (𝓡 4) W) := by
  letI := euclidean (𝓡 4) W
  letI := manifold (𝓡 4) W
  exact oriented_pullback (fullInterior W).symm o

end SurfaceConcordance.Sum.Glue.Six
