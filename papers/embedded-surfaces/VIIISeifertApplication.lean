import VIIIGeometricSeifert
import VIIIHyperbolicGeometryCore

/-! The knot polynomial is computed from an actual geometric Seifert
matrix. Its unit test is independent of the choice, by comparison with
one and the same positive Alexander cover. -/
noncomputable section
open Set Function Topology CategoryTheory OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry
open ClassicalSupply Kleinian
local notation "Λ" => LaurentPolynomial ℤ

def Surfaces : Prop := ∀ K,∃ (P : Page K) (n : ℕ),Nonempty (BasisCurves P n)

/-- Classical Seifert-matrix presentation for the positive cyclic cover;
the row index is the oriented basis knot and the column is pushed off. -/
def Presentation : Prop :=
  ∀ J : Covered (round 0) (round 2),∀ V,IsSeifert J.knot V →
    Nonempty (J.cover.AlexanderModule ≃ₗ[Λ] Presented V.pairing)

def SeifertType : Prop :=
  ∀ K V,IsSeifert K V → (V.pairing-V.pairing.transpose).det=1

def Friedl : Prop :=
  ∀ V : Seifert.Form,(V.pairing-V.pairing.transpose).det=1 →
    ∃ K W,Hyperbolic K ∧ IsSeifert K W ∧ Seifert.SEquivalent W V

def UnitPolynomial (K : ClassicalKnot) : Prop :=
  ∃ V,IsSeifert K V ∧ IsUnit (matrix V.pairing).det

def Kalfagianni : Prop := ∀ n : ℕ,∃ K,Hyperbolic K ∧ (n:ℝ)<knotVolume K ∧ UnitPolynomial K

theorem unit_iff (pres : Presentation) (J : Covered (round 0) (round 2)) {V : Seifert.Form}
    (hv : IsSeifert J.knot V) : IsUnit (matrix V.pairing).det ↔ Subsingleton J.cover.AlexanderModule := by
  obtain ⟨e⟩:=pres J V hv
  rw [←subsingleton_iff_unit]
  exact ⟨fun h=>⟨fun x y=>e.injective (h.elim _ _)⟩,
         fun h=>⟨fun x y=>e.symm.injective (h.elim _ _)⟩⟩

theorem unit_independent (gen : PositiveGenerator (round 0) (round 2)) (pres : Presentation)
    {K : ClassicalKnot} {V W : Seifert.Form} (v : IsSeifert K V) (w : IsSeifert K W) :
    IsUnit (matrix V.pairing).det ↔ IsUnit (matrix W.pairing).det := by
  obtain ⟨J,eqn⟩:=covered_of_meridian _ _ (meridional gen) K
  exact (unit_iff pres J (eqn ▸ v)).trans (unit_iff pres J (eqn ▸ w)).symm

def invariants (forms : ∀ K,∃ V,IsSeifert K V) : Invariants where
  hyperbolic := Hyperbolic
  volume := knotVolume
  seifert := IsSeifert
  polynomial K := (matrix (forms K).choose.pairing).det

theorem matrix_inputs (gen : PositiveGenerator (round 0) (round 2)) (forms : ∀ K,∃ V,IsSeifert K V)
    (pres : Presentation) (skew : SeifertType) (friedl : Friedl) (large : Kalfagianni) :
    Matrices (invariants forms) where
  exists_matrix := forms
  alternating := skew
  unit_determinant K _ h := unit_independent gen pres (forms K).choose_spec h
  friedl := friedl
  kalfagianni n := by
    obtain ⟨K,h,v,V,mat,unit⟩:=large n
    exact ⟨K,h,v,(unit_independent gen pres mat (forms K).choose_spec).mp unit⟩

end EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry.unit_iff
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry.unit_independent
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry.matrix_inputs
