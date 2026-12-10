import EmbeddedSurfaces.Geometry.TubularExterior

/-! Restrict an ambient isotopy relative to the embedded surface to the
open complement. The bundle identification can reparameterize every normal
circle differently. Only the chosen fiber needs an orientation comparison. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.ProductTube
open OAI.AlgebraicTopology.VanKampen
variable {X : ClosedOriented 4} {F : SurfaceIn X} (T : ProductTube F.parametrization)
  (h : positive X × positive F.surface) (hc : h ∈ compatible F)
abbrev exteriorAction := complementHomeomorph h.1.val h.2.val hc

/-- A family of genuine ambient homeomorphisms starting at the identity and
fixing the parameterized surface throughout. -/
structure RelativeIsotopy (F : SurfaceIn X) where
  stage : unitInterval → X.carrier ≃ₜ X.carrier
  continuous : Continuous (fun u : unitInterval × X.carrier => stage u.1 u.2)
  inverseContinuous : Continuous (fun u : unitInterval × X.carrier => (stage u.1).symm u.2)
  initial : ∀ x, stage 0 x = x
  fixed : ∀ t s, stage t (F.parametrization s) = F.parametrization s

private def onComplement (J : RelativeIsotopy F) (t : unitInterval) (x : OpenComplement F.parametrization) :
    OpenComplement F.parametrization :=
  ⟨J.stage t x.val,by
    rintro ⟨s,hs⟩
    exact x.property ⟨s,(J.stage t).injective ((J.fixed t s).trans hs)⟩⟩

private theorem onComplement_continuous (J : RelativeIsotopy F) :
    Continuous (fun u : unitInterval × OpenComplement F.parametrization => onComplement J u.1 u.2) :=
  (J.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- Concrete consequence of a relative ambient isotopy aligning the boundary
circle bundles. This is a homotopy in the actual embedded complement. -/
def normalHomotopy (J : RelativeIsotopy F) (v : C(F.surface.carrier × Circle,Circle))
    (boundary_eq : ∀ u : F.surface.carrier × Circle, J.stage 1 (h.1.val (T.chart (u.1,u.2.val))) =
      T.chart (h.2.val u.1,(v u).val)) :
    ((exteriorAction h hc : C(OpenComplement F.parametrization,OpenComplement F.parametrization)).comp T.boundary).Homotopy (T.boundary.comp (Boundary.bundleMap h.2.val v)) where
  toFun t := onComplement J t.1 (exteriorAction h hc (T.boundary t.2))
  continuous_toFun := (onComplement_continuous J).comp (continuous_fst.prodMk
    ((exteriorAction h hc).continuous.comp (T.boundary.continuous.comp continuous_snd)))
  map_zero_left u := Subtype.ext (J.initial _)
  map_one_left u := Subtype.ext (boundary_eq u)

/-- A relative isotopy supplied by normal-bundle uniqueness, together with
degree +1 on the reference normal circle, suffices for full push-off
naturality for this arbitrary compatible ambient homeomorphism. -/
theorem normalized_of_isotopy (p : F.surface.carrier) (δ : Arrow p (h.2.val p))
    (J : RelativeIsotopy F) (v : C(F.surface.carrier × Circle,Circle))
    (orientation : (Boundary.fiberMap p v).Homotopy (ContinuousMap.id Circle))
    (bundle : ∀ u : F.surface.carrier × Circle, J.stage 1 (h.1.val (T.chart (u.1,u.2.val))) =
      T.chart (h.2.val u.1,(v u).val))
    (χ : Loops _ (T.boundary (p,1)) →* RimIncidence.Zc)
    (positive : χ (Boundary.meridian T.boundary p) = .ofAdd 1)
    (derived : (Boundary.sectionHom T.boundary p).range ≤ commutator _) :
    ∃ a : Arrow (T.boundary (p,1)) (exteriorAction h hc (T.boundary (p,1))),
      let Φ := Based.equivalence (exteriorAction h hc) a
      Φ (Boundary.meridian T.boundary p) = Boundary.meridian T.boundary p ∧
        Φ.toMonoidHom.comp (Boundary.sectionHom T.boundary p) =
          (Boundary.sectionHom T.boundary p).comp (Based.equivalence h.2.val δ).toMonoidHom :=
  Boundary.normalized_bundle T.boundary p v orientation h.2.val δ (exteriorAction h hc)
    (T.normalHomotopy h hc J v bundle) χ positive derived

end EmbeddedSurfaces.Geometry.ProductTube
