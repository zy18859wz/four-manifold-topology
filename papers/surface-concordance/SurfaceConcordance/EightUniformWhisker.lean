import SurfaceConcordance.EightUniformAgreement

/-! Characters with abelian target are insensitive to the access path
and to free homotopy. We use these facts on the actual old and new
open pieces in a pair-dependent star. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six.History
open Geometric Set Topology Manifold SmoothInterior DiskBundle
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false
open GraphBuild.Cyclic Band.Family CategoryTheory
variable {S X Z : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Z]
    {z : Z} {s : S}

theorem change_access (χ : FundamentalGroup Z z →* Bit) {x : Z} (a b : Path z x)
    (g : FundamentalGroup Z x) : χ (accessHom a g) = χ (accessHom b g) := by
  let u := Band.basedLoop a b
  have e : accessHom a g = u⁻¹ * (accessHom b g) * u := by
    rw [mul_assoc,eq_inv_mul_iff_mul_eq]
    apply End.ext
    change (arr a ≫ g.asHom ≫ inv (arr a)) ≫ (arr a ≫ inv (arr b)) =
      (arr a ≫ inv (arr b)) ≫ (arr b ≫ g.asHom ≫ inv (arr b))
    simp [Category.assoc]
  rw [e,map_mul,map_mul,map_inv]
  simp [mul_comm,mul_assoc,mul_left_comm]

theorem homotopic_character (χ : FundamentalGroup Z z →* Bit) {f g : C(S,Z)}
    (h : f.Homotopic g) (a : Path z (f s)) (b : Path z (g s)) :
    χ.comp (surfaceHom f s a) = χ.comp (surfaceHom g s b) := by
  obtain ⟨H⟩ := h
  apply MonoidHom.ext
  intro u
  have e : surfaceHom f s a u = surfaceHom g s (a.trans (H.evalAt s)) u := by
    apply End.ext
    let v := H.evalAt s
    have he : (FundamentalGroup.map f s u).asHom ≫ arr v =
        arr v ≫ (FundamentalGroup.map g s u).asHom := conjugate_eval s H u
    change arr a ≫ (FundamentalGroup.map f s u).asHom ≫ inv (arr a) =
      arr (a.trans v) ≫ (FundamentalGroup.map g s u).asHom ≫ inv (arr (a.trans v))
    rw [show arr (a.trans v) = arr a ≫ arr v from rfl,IsIso.inv_comp,Category.assoc,← Category.assoc (arr v),← he]
    simp [Category.assoc]
  rw [MonoidHom.comp_apply,e]
  exact change_access χ _ b (FundamentalGroup.map g s u)

theorem whiskered_composite (χ : FundamentalGroup Z z →* Bit) (c : C(X,Z)) (f : C(S,X))
    {x : X} (a : Path z (c x)) (b : Path x (f s)) :
    (χ.comp (surfaceHom c x a)).comp (surfaceHom f s b) =
      χ.comp (surfaceHom (c.comp f) s (a.trans (b.map c.continuous))) := by
  apply MonoidHom.ext
  intro g
  have eq : FundamentalGroup.map (c.comp f) s g = FundamentalGroup.map c (f s) (FundamentalGroup.map f s g) :=
    End.ext Path.Homotopic.Quotient.map_comp
  apply congrArg χ
  change accessHom a (FundamentalGroup.map c x (rebaseLoop b (FundamentalGroup.map f s g))) =
    accessHom (a.trans (b.map c.continuous)) (FundamentalGroup.map (c.comp f) s g)
  rw [map_rebaseLoop,eq]
  apply End.ext
  let t := b.map c.continuous
  let g' := FundamentalGroup.map c (f s) (FundamentalGroup.map f s g)
  change arr a ≫ (arr t ≫ g'.asHom ≫ inv (arr t)) ≫ inv (arr a) =
    (arr a ≫ arr t) ≫ g'.asHom ≫ inv (arr a ≫ arr t)
  rw [IsIso.inv_comp]
  simp only [Category.assoc]

theorem trivial_constant (χ : FundamentalGroup Z z →* Bit) {f : C(S,Z)} {t : Z}
    (h : f.Homotopic (ContinuousMap.const S t)) (a : Path z (f s)) :
    χ.comp (surfaceHom f s a) = 1 := by
  obtain ⟨H⟩ := h
  rw [homotopic_character χ ⟨H⟩ a (a.trans (H.evalAt s))]
  apply MonoidHom.ext
  intro g
  have e : FundamentalGroup.map (ContinuousMap.const S t) s g = 1 := by
    obtain ⟨b,hb⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    rw [show g = FundamentalGroup.fromPath ⟦b⟧ from End.ext hb.symm]
    rfl
  change χ (accessHom (a.trans (H.evalAt s)) (FundamentalGroup.map (ContinuousMap.const S t) s g)) = 1
  rw [e,map_one,map_one]

end SurfaceConcordance.Sum.Glue.Six.History
