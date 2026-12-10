import SeifertEquivalence

/-! The two parts of v2 Proposition 15.3, conditional on one common
Seifert presentation theorem and the geometric input of Friedl,
Kalfagianni and Mostow–Prasad. -/
noncomputable section
open Matrix Function
namespace EmbeddedSurfaces.Geometry.KnotChoice
local notation "Λ" => LaurentPolynomial ℤ

/-- For a square presentation, the presented Laurent module vanishes
exactly when the determinant is a unit. -/
theorem subsingleton_iff_unit {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) :
    Subsingleton (Presented V) ↔ IsUnit (matrix V).det := by
  refine ⟨fun h => ?_,trivial_of_det V⟩
  have full := Submodule.Quotient.subsingleton_iff.mp h
  exact (matrix V).isUnit_iff_isUnit_det.mp (Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp full))

variable {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}

private theorem volume_bound (vol : ClassicalKnot→ℝ) (L : List (Covered o₁ o₃)) :
    ∃ b : ℝ, ∀ y∈L,vol y.knot≤b := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons y L ih =>
    obtain ⟨b,h⟩:=ih
    refine ⟨max (vol y.knot) b,fun z hz=>?_⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · exact le_max_left ..
    · exact (h z hz).trans (le_max_right ..)

/-- A hyperbolic representative and a strictly increasing supply beyond it
and all preassigned hyperbolic knots. All of their module comparisons
refer to the given positive meridional covers. -/
theorem prescribed_and_trivial (hyperbolic : ClassicalKnot→Prop) (vol : ClassicalKnot→ℝ)
    (isSeifert : Covered o₁ o₃→Seifert.Form→Prop)
    (existence : ∀ K,∃ V,isSeifert K V)
    (present : ∀ K V,isSeifert K V → Nonempty (K.cover.AlexanderModule ≃ₗ[Λ] Presented V.pairing))
    (friedl : ∀ K V,isSeifert K V → ¬Subsingleton K.cover.AlexanderModule →
      ∃ J W,hyperbolic J.knot ∧ isSeifert J W ∧ Seifert.SEquivalent W V)
    (kalfagianni : ∀ h:ℝ,∃ J V,hyperbolic J.knot ∧ h<vol J.knot ∧ isSeifert J V ∧ IsUnit (matrix V.pairing).det)
    (rigid : ∀ A B : Covered o₁ o₃,hyperbolic A.knot → hyperbolic B.knot →
      Nonempty (A.group ≃* B.group) → vol A.knot=vol B.knot)
    (K : Covered o₁ o₃) (prior : List (Covered o₁ o₃)) (priorHyperbolic : ∀ A∈prior,hyperbolic A.knot) :
    ∃ (sharp : Covered o₁ o₃) (L : ℕ→Covered o₁ o₃),
      hyperbolic sharp.knot ∧ Nonempty (sharp.cover.AlexanderModule ≃ₗ[Λ] K.cover.AlexanderModule) ∧
      (∀ i,hyperbolic (L i).knot ∧ Subsingleton (L i).cover.AlexanderModule) ∧
      StrictMono (fun i=>vol (L i).knot) ∧ (∀ i j,i≠j → ¬Nonempty ((L i).group ≃* (L j).group)) ∧
      ∀ i A,A∈sharp::prior → vol A.knot<vol (L i).knot ∧ ¬Nonempty ((L i).group ≃* A.group) := by
  classical
  choose M hM using existence
  have showMatrix (K : Covered o₁ o₃) := present K (M K) (hM K)
  have supply (h : ℝ) : ∃ J : Covered o₁ o₃,hyperbolic J.knot ∧ h<vol J.knot ∧
      IsUnit (matrix (M J).pairing).det := by
    obtain ⟨J,V,hyp,large,form,unit⟩ := kalfagianni h
    let _ := trivial_of_det _ unit
    let _ := (present J V form).some.injective.subsingleton
    exact ⟨J,hyp,large,(subsingleton_iff_unit _).mp ((showMatrix J).some.symm.injective.subsingleton)⟩
  obtain ⟨J,hyp,_,unit⟩ := supply 0
  have zero : Subsingleton J.cover.AlexanderModule := by
    let _ := trivial_of_det _ unit
    exact (showMatrix J).some.injective.subsingleton
  obtain ⟨sharp,hs,represented⟩ := friedl_module hyperbolic isSeifert (fun K=>⟨M K,hM K⟩)
    present friedl ⟨J,hyp,zero⟩ K
  obtain ⟨bound,hb⟩ := volume_bound vol (sharp::prior)
  let high (A : ClassicalKnot) := hyperbolic A ∧ bound<vol A
  have plenty (h : ℝ) : ∃ J : Covered o₁ o₃,high J.knot ∧ h<vol J.knot ∧ IsUnit (matrix (M J).pairing).det := by
    obtain ⟨A,hyp,large,unit⟩ := supply (max h bound)
    exact ⟨A,⟨hyp,(le_max_right ..).trans_lt large⟩,(le_max_left ..).trans_lt large,unit⟩
  obtain ⟨L,info,mono,separate,_⟩ := volume_sequence high vol (fun K=>(M K).rank)
    (fun K=>(M K).pairing) showMatrix plenty (fun A B hA hB => rigid A B hA.1 hB.1) [] (by simp)
  refine ⟨sharp,L,hs,represented,fun i=>⟨(info i).1.1,(info i).2⟩,mono,separate,fun i A hA=>?_⟩
  have small := (hb A hA).trans_lt (info i).1.2
  have real : hyperbolic A.knot := by
    rcases List.mem_cons.mp hA with rfl|ha
    · exact hs
    · exact priorHyperbolic A ha
  exact ⟨small,fun iso => small.ne (rigid _ _ (info i).1.1 real iso).symm⟩
end EmbeddedSurfaces.Geometry.KnotChoice
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.subsingleton_iff_unit
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.prescribed_and_trivial
