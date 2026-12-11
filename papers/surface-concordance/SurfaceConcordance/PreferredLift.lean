import SurfaceConcordance.CoverLabels

/-! The based path in §2 determines a particular lift to the supplied cover.
The subgroup condition is tested in π₁(X, p w), before transporting the
basepoint to the endpoint of the path. -/
namespace SurfaceConcordance

open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S E X : Type*} [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace X]
  [PathConnectedSpace S] [LocallyPathConnectedSpace S]
  (p : C(E,X)) (cov : IsCoveringMap (p : E → X)) (w : E) (f : C(S,X)) (v : S)
  (whisker : Path (p w) (f v))

/-- Start the given base path at the specified point of the pointed cover. -/
def preferredPoint : (p : E → X) ⁻¹' {f v} := cov.monodromy ⟦whisker⟧ ⟨w,rfl⟩

/-- The based loop follows the base path, the image of a source loop, then its reverse. -/
def basedImageLoop (a : FundamentalGroup S v) : FundamentalGroup X (p w) :=
  .of (FundamentalGroupoid.fromPath ⟦whisker⟧ ≫ (FundamentalGroup.map f v a).asHom ≫
    inv (FundamentalGroupoid.fromPath ⟦whisker⟧))

theorem existsUnique_preferredLift
    (h : ∀ a : FundamentalGroup S v, basedImageLoop p w f v whisker a ∈ pointedSubgroup p w) :
    ∃! F : C(S,E), F v = (preferredPoint p cov w f v whisker).val ∧ (p : E → X) ∘ F = f := by
  let b := preferredPoint p cov w f v whisker
  apply cov.existsUnique_continuousMap_lifts_of_range_le b.property
  rintro _ ⟨a, rfl⟩
  obtain ⟨l,hl⟩ := h a
  let P := FundamentalGroupoid.map p
  let base := FundamentalGroupoid.fromPath ⟦whisker⟧
  let c := FundamentalGroupoid.fromPath (cov.liftPathQuotient ⟦whisker⟧ ⟨w,rfl⟩)
  let e := congrArg FundamentalGroupoid.mk b.property
  have hc : P.map c = base ≫ eqToHom e.symm := by
    have hh := cov.map_liftPathQuotient ⟦whisker⟧ (⟨w,rfl⟩ : (p : E → X) ⁻¹' {p w})
    rw [← FundamentalGroupoid.conj_eqToHom, eqToHom_refl, Category.id_comp] at hh
    exact hh
  have hk : P.map l.asHom = base ≫ (FundamentalGroup.map f v a).asHom ≫ inv base :=
    congrArg End.asHom hl
  let r : FundamentalGroup E b.val := .of (inv c ≫ l.asHom ≫ c)
  refine ⟨r, ?_⟩
  apply End.ext
  rw [FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.cast (P.map (inv c ≫ l.asHom ≫ c)) b.property.symm b.property.symm = _
  rw [← FundamentalGroupoid.conj_eqToHom, Functor.map_comp, Functor.map_comp, Functor.map_inv]
  simp [hc, hk, Category.assoc]

end

end SurfaceConcordance
