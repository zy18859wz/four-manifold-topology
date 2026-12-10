import EmbeddedSurfaces.Geometry.RimSurgeryHistory
import EmbeddedSurfaces.Geometry.NormalBoundaryGerm

/-! Naturality on each constructed finite history. The homomorphisms are
taken on the physical surface and open complement at the terminal stage. -/
noncomputable section
open Set Function OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Rim.History
open RimIncidence
variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X)
    (q : S.carrier) (sites : List (Site S))
local notation "Z" => B.perform sites
local notation "ρ" => (Z).push q
local notation "μ" => Boundary.meridian (Z).tube.boundary q

/-- Every compatible pair of orientation-preserving homeomorphisms admits
one basing for which the full terminal push-off commutes and the
coordinate meridian maps to itself or its inverse. -/
theorem Embedded.history_naturality (norm : B.NormalizedAt q)
    (h : positive X × positive S) (hc : h ∈ compatible (Z).surfaceIn)
    (δ : Arrow q (h.2.val q)) :
    ∃ a : Arrow ((Z).section q) (ProductTube.exteriorAction (F:=(Z).surfaceIn) h hc ((Z).section q)),
      let Φ := Based.equivalence (ProductTube.exteriorAction (F:=(Z).surfaceIn) h hc) a
      (Φ μ=μ ∨ Φ μ=μ⁻¹) ∧ Φ.toMonoidHom.comp ρ = (ρ).comp (Based.equivalence h.2.val δ).toMonoidHom := by
  obtain ⟨e,pos,null⟩ := B.normalized_history q sites norm
  apply ProductTube.normalized_germ (F:=(Z).surfaceIn) (Z).tube h hc q δ e pos
  rintro _ ⟨x,rfl⟩
  rw [←Group.Abelianization.ker_of]
  exact null x

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.history_naturality
