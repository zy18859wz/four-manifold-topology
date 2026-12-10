import VIIISeifertApplication

/-! Genuine displaced curves in a Seifert bicollar. Positive displacement
of any size gives the same signed linking entry. The two classical matrix
comparisons only need to be proved on embedded geometric bases. -/
noncomputable section
open Function Set Topology ContinuousMap Matrix
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry
variable {K : ClassicalKnot} {P : Page K} {n : ℕ}

private def off (b : BasisCurves P n) (i j : Fin n) (x : S₁) (r : ℝ) (hr : r≠0) :
    OpenComplement (b.knot i).val :=
  ⟨P.collar (b.curve j x,r),by
    rintro ⟨u,hu⟩
    have eqn := P.collarEmbedding.injective ((P.center (b.curve i u)).trans hu)
    exact hr (congrArg Prod.snd eqn).symm⟩

def BasisCurves.pushAt (b : BasisCurves P n) (i j : Fin n) (r : ℝ) (hr : r≠0) :
    C(S₁,OpenComplement (b.knot i).val) :=
  ⟨fun x=>off b i j x r hr,(P.collar.continuous.comp ((b.curve j).continuous.prodMk continuous_const)).subtype_mk _⟩

/-- The push-off used in the signed matrix can be moved to an arbitrarily
small positive height without crossing the basis knot in its first index. -/
def BasisCurves.positivePush (b : BasisCurves P n) (i j : Fin n) (r : ℝ) (hr : 0<r) :
    (b.pushAt i j r hr.ne').Homotopy (b.parallel i j) where
  toFun p := off b i j p.2 ((1-p.1.val)*r+p.1.val) (by
    by_cases h : p.1.val=1
    · simp [h]
    · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne p.1.property.2 h)) hr) p.1.property.1).ne')
  continuous_toFun := Continuous.subtype_mk (P.collar.continuous.comp
    (((b.curve j).continuous.comp continuous_snd).prodMk (by fun_prop))) _
  map_zero_left x := Subtype.ext (by simp [off,BasisCurves.pushAt])
  map_one_left x := Subtype.ext (by simp [off,BasisCurves.parallel])

theorem BasisCurves.positive_entry (b : BasisCurves P n) (i j : Fin n) {r : ℝ} (hr : 0<r) :
    (integralHomology 1).map (TopCat.ofHom (b.pushAt i j r hr.ne')) (round 0 1) =
    (integralHomology 1).map (TopCat.ofHom (b.parallel i j)) (round 0 1) :=
  MeridianBoundary.Sign.htpy 1 (b.positivePush i j r hr) _

def entries (b : BasisCurves P n) (l : ∀ i,Homology 1 (OpenComplement (b.knot i).val) ≃ₗ[ℤ] ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j=>l i ((integralHomology 1).map (TopCat.ofHom (b.parallel i j)) (round 0 1))

/-- A geometric presentation on each embedded curve basis suffices for
every matrix in the conventional basis-independent formulation. -/
theorem presentation_from_bases
    (onBasis : ∀ (J : Covered (round 0) (round 2)) (P : Page J.knot) (n : ℕ)
      (b : BasisCurves P n) (l : ∀ i,Homology 1 (OpenComplement (b.knot i).val) ≃ₗ[ℤ] ℤ),
      (∀ i,Links (b.knot i) (l i)) →
      Nonempty (J.cover.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] Presented (entries b l))) :
    Presentation := by
  intro J V hv
  induction hv with
  | geometric P n b l s => exact onBasis J P n b l s
  | change h U prev => exact prev.map fun e=> e.trans (Seifert.congruenceEquiv U _)

private theorem det_congr {n : ℕ} (U : (Matrix (Fin n) (Fin n) ℤ)ˣ) (V : Matrix (Fin n) (Fin n) ℤ) :
    (Seifert.congruence U V-(Seifert.congruence U V).transpose).det=(V-V.transpose).det := by
  have mult : Seifert.congruence U V-(Seifert.congruence U V).transpose =
      (↑U:Matrix _ _ ℤ)*(V-V.transpose)*(↑U:Matrix _ _ ℤ).transpose := by
    simp [Seifert.congruence,Matrix.transpose_mul,mul_sub,sub_mul,mul_assoc]
  rw [mult,det_mul,det_mul,det_transpose]
  have unit := (Matrix.isUnit_iff_isUnit_det _).mp U.isUnit
  rcases Int.isUnit_iff.mp unit with pos|neg <;> simp [*]

/-- The skew determinant requires no new input after a unimodular rebasing. -/
theorem seifertType_from_bases
    (onBasis : ∀ (K : ClassicalKnot) (P : Page K) (n : ℕ) (b : BasisCurves P n)
      (l : ∀ i,Homology 1 (OpenComplement (b.knot i).val) ≃ₗ[ℤ] ℤ),
      (∀ i,Links (b.knot i) (l i)) → (entries b l - (entries b l).transpose).det=1) :
    SeifertType := by
  intro K V hv
  induction hv with
  | geometric P n b l s => exact onBasis K P n b l s
  | change h U prev => exact (det_congr U _).trans prev

end EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry.BasisCurves.positive_entry
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry.presentation_from_bases
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry.seifertType_from_bases
