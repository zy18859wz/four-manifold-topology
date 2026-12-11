import SurfaceConcordance.PreferredLift

/-! The preferred basepoint furnished by whisker lifting gives the full
upstairs fundamental group when the pointed cover has the prescribed image
subgroup. No conclusion about an arbitrary unmarked lift is used. -/

noncomputable section
namespace SurfaceConcordance
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S E X : Type*} [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E,X)) (cov : IsCoveringMap (p : E → X)) (w : E)
    (f : C(S,X)) (v : S) (whisker : Path (p w) (f v))

/-- Equality of the two actual sets of based loops in π₁(X,p(w)). -/
def HasWhiskeredImage : Prop :=
  Set.range (basedImageLoop p w f v whisker) = (pointedSubgroup p w : Set _)

theorem preferredLift_surjective (himage : HasWhiskeredImage p w f v whisker)
    (F : C(S,E)) (hb : F v = (preferredPoint p cov w f v whisker).val)
    (hf : (p : E → X) ∘ F = f) : Function.Surjective (FundamentalGroup.map F v) := by
  have hf' : p.comp F = f := ContinuousMap.ext (congrFun hf)
  subst f
  let P := FundamentalGroupoid.map p
  let base := FundamentalGroupoid.fromPath ⟦whisker⟧
  let lifted := cov.liftPathQuotient ⟦whisker⟧ (⟨w,rfl⟩ : (p : E → X) ⁻¹' {p w})
  let c := FundamentalGroupoid.fromPath (lifted.cast rfl hb)
  have hc : P.map c = base := by
    change (lifted.cast rfl hb).map p = ⟦whisker⟧
    rw [Path.Homotopic.Quotient.map_cast]
    have hh := cov.map_liftPathQuotient ⟦whisker⟧ (⟨w,rfl⟩ : (p : E → X) ⁻¹' {p w})
    change lifted.map p = _ at hh
    rw [hh, Path.Homotopic.Quotient.cast_cast]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  intro b
  let l : FundamentalGroup E w := .of (c ≫ b.asHom ≫ inv c)
  have hmem : FundamentalGroup.map p w l ∈ Set.range (basedImageLoop p w (p.comp F) v whisker) :=
    himage.symm ▸ (show FundamentalGroup.map p w l ∈ pointedSubgroup p w from ⟨l,rfl⟩)
  obtain ⟨a,ha⟩ := hmem
  have hk : base ≫ (FundamentalGroup.map (p.comp F) v a).asHom ≫ inv base =
      P.map (c ≫ b.asHom ≫ inv c) := congrArg End.asHom ha
  simp only [Functor.map_comp,Functor.map_inv,hc] at hk
  have h : (FundamentalGroup.map (p.comp F) v a).asHom = P.map b.asHom := by
    simpa only [Category.assoc,IsIso.hom_inv_id_assoc,IsIso.inv_hom_id_assoc,
      IsIso.inv_hom_id,Category.comp_id] using
      (congrArg (fun u => inv base ≫ u ≫ base) hk)
  refine ⟨a, End.ext (cov.injective_path_homotopic_map (F v) (F v) ?_)⟩
  change (a.asHom.map F).map p = b.asHom.map p
  rw [← Path.Homotopic.Quotient.map_comp]
  exact h

/-- This is the actual induced homomorphism upstairs upgraded to an
isomorphism, with injectivity assumed only of the map downstairs. -/
def preferredLiftFundamentalEquiv (himage : HasWhiskeredImage p w f v whisker)
    (F : C(S,E)) (hb : F v = (preferredPoint p cov w f v whisker).val)
    (hf : (p : E → X) ∘ F = f) (hi : Function.Injective (FundamentalGroup.map f v)) :
    FundamentalGroup S v ≃* FundamentalGroup E (F v) := by
  apply MulEquiv.ofBijective (FundamentalGroup.map F v)
  refine ⟨?_,preferredLift_surjective p cov w f v whisker himage F hb hf⟩
  have hf' : p.comp F = f := ContinuousMap.ext (congrFun hf)
  subst f
  intro a b h
  apply hi
  apply End.ext
  change a.asHom.map (p.comp F) = b.asHom.map (p.comp F)
  rw [Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_comp]
  exact congrArg (fun k : Path.Homotopic.Quotient (F v) (F v) => k.map p) (congrArg End.asHom h)

theorem preferredLiftFundamentalEquiv_apply (himage : HasWhiskeredImage p w f v whisker)
    (F : C(S,E)) (hb : F v = (preferredPoint p cov w f v whisker).val)
    (hf : (p : E → X) ∘ F = f) (hi : Function.Injective (FundamentalGroup.map f v))
    (a : FundamentalGroup S v) :
    preferredLiftFundamentalEquiv p cov w f v whisker himage F hb hf hi a =
      FundamentalGroup.map F v a := rfl

/-- The actual unique preferred lift exists with surjective induced map.
The local path-connectedness assumption is used only for constructing the lift. -/
theorem existsUnique_preferredLift_surjective [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (himage : HasWhiskeredImage p w f v whisker) :
    ∃! F : C(S,E), F v = (preferredPoint p cov w f v whisker).val ∧
      (p : E → X) ∘ F = f ∧ Function.Surjective (FundamentalGroup.map F v) := by
  have inc (a : FundamentalGroup S v) : basedImageLoop p w f v whisker a ∈ pointedSubgroup p w :=
    (Set.ext_iff.mp himage _).mp ⟨a,rfl⟩
  obtain ⟨F,⟨hFv,hF⟩,hu⟩ := existsUnique_preferredLift p cov w f v whisker inc
  exact ⟨F,⟨hFv,hF,preferredLift_surjective p cov w f v whisker himage F hFv hF⟩,
    fun G hG => hu G ⟨hG.1,hG.2.1⟩⟩

end SurfaceConcordance
