module

public import Brunnian.AtlasSpectrum.Recover
public import Brunnian.AtlasSpectrum.Comparison
public import Brunnian.Paper.SectionFour

/-!
# Theorem 4.4 for charted manifolds

The comparison with the presented satellite concerns the labelled link
in the ambient sphere. The exterior, complement, attached solids and
surgery diffeomorphism may all be given independently in smooth charts.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits Classifying

variable {E F G N : Type} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace G] [TopologicalSpace N] {m : ℕ} {p : Fin m → ℕ}
    {A : Atlas 4 E} {X : Atlas 4 F} {O : Atlas 4 G} {Y : Atlas 4 N}
    {M : Four} {K : Tubed M} {U D : LinkData (Fin m)}

theorem Classifying.Atlas.Link.of_spectra (L : A.Link X O Y (Fin m))
    (W : Whitney) (H : FirstHurewicz) (C : InteriorCollar)
    (T : RestrictionInputs) (R : RecognitionInputs) (label : L.Labelled D)
    (s : Spectra D p) : Atlas.LinkTables L p := by
  obtain ⟨P,e,h⟩ := L.sphere D label
  obtain ⟨B⟩ := L.models W P e
  have eq : D.L = B.data.L := funext fun i => (h i).symm.trans (B.component i).symm
  obtain ⟨a⟩ := LinkData.change_coordinates R eq
  exact B.tables W H C (s.transport T R a)

namespace Paper
open Library

/-- Arbitrary product faces and charted copies of the three manifolds.
The fourth conclusion gives the actual interior and all its smooth
parametrizations, with meridians specified by inclusion. -/
theorem theorem_4_4_tables_atlas (g : Geometry) (s : Smoothing) (d : Doubles)
    (l : Lifting) (t : Surfaces) (r : Rigidity) (H : FirstHurewicz)
    (S : Presented K (axisWord p) U D) (hm : 2 ≤ m) (hp : ∀ i, 0 < p i)
    (h : Hypothesis11 K) (L : A.Link X O Y (Fin m)) (label : L.Labelled D) :
    Atlas.LinkTables L p := by
  let P := g.spectrum s d l t r
  exact L.of_spectra l.whitney H (standard_interior_collar s.collar)
    P.restriction P.links.recognition label (theorem_4_4 g s d l t r S hm hp h)

theorem theorem_4_4_atlas (g : Geometry) (s : Smoothing) (d : Doubles)
    (l : Lifting) (t : Surfaces) (r : Rigidity) (H : FirstHurewicz)
    (S : Presented K (axisWord p) U D) (hm : 2 ≤ m) (hp : ∀ i, 0 < p i)
    (h : Hypothesis11 K) (L : A.Link X O Y (Fin m)) (label : L.Labelled D) :
    Atlas.LinkFormula L p :=
  (theorem_4_4_tables_atlas g s d l t r H S hm hp h L label).toLinkFormula

end Paper
end Brunnian
