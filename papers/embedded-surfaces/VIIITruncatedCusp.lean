import VIIIHyperbolicCusps

/-! The standard closed embedded truncated torus cusp yields escaping
level tori. Compactness of inverse images supplies the uniform level. -/
noncomputable section
open Set Function Topology
open scoped NNReal
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
open Rim.OrientedCap.TorusLevels

/-- The torus case of finite-volume thick–thin decomposition. A closed
half of the full parabolic cusp cover embeds as a closed subset of the
manifold. No chosen compact set or escaping family occurs in the law. -/
def TruncatedCusp : Prop :=
  ∀ (G : Type) [Group G] (A : Lattice G), ¬CompactSpace (Orbit A.rho) →
    ∃ (H : Subgroup G) (c : Torus × ℝ ≃ₜ Orbit (A.rho.comp H.subtype)),
      IsClosedEmbedding (fun p : Torus × ℝ≥0 => A.intermediate H (c (p.1,(p.2:ℝ))))

theorem ends_of_truncation (thin : TruncatedCusp) : CuspEnds := by
  intro G _ A noncompact
  obtain ⟨H,c,closed⟩:=thin G A noncompact
  refine ⟨H,c,?_⟩
  intro C hc
  let j:=fun p : Torus × ℝ≥0 => A.intermediate H (c (p.1,(p.2:ℝ)))
  have compact : IsCompact (j ⁻¹' C) := closed.isCompact_preimage hc
  obtain ⟨R,upper⟩:=compact.bddAbove_image (f:=Prod.snd) continuous_snd.continuousOn
  refine ⟨((R+1:ℝ≥0):ℝ),?_⟩
  intro x hx
  have h : R+1≤R := upper ⟨(x,R+1),hx,rfl⟩
  exact (lt_add_one R).not_ge h

end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.ends_of_truncation
