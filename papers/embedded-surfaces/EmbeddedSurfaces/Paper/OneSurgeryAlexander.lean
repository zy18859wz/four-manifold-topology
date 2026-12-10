import EmbeddedSurfaces.Algebra.AlexanderSplitting
import EmbeddedSurfaces.Algebra.SurgeryDiagrams

/-! The two group-side Laurent module calculations of Proposition 15.1. -/

namespace EmbeddedSurfaces.Paper
open Alexander
universe u
variable {G K : Type u} [Group G] [Group K] (a : Marking G) (b : Marking K)

/-- Amalgamation along the two positive meridians adds the full knot module. -/
noncomputable def diskAlexander :
    Carrier (Disk.marking a b) ≃ₗ[LaurentPolynomial ℤ] Carrier a × Carrier b :=
  (Disk.diagram a b).moduleEquiv

/-- The product-vertex surgery also adds the full module, with no quotient
by the old slope. The pushout formula holds even without edge injectivity. -/
noncomputable def rimAlexander (h : G) (hc : Commute a.meridian h) (hz : a.character h = 1) :
    Carrier (Rim.marking a b h hc) ≃ₗ[LaurentPolynomial ℤ] Carrier a × Carrier b :=
  (Rim.diagram a b h hc hz).moduleEquiv

end EmbeddedSurfaces.Paper
