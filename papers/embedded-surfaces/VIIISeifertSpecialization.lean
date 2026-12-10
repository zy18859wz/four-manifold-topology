import SeifertKnotChoice

/-! Specialization at one of the Laurent presentation of an Alexander module. -/

noncomputable section
open Function Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
namespace EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry

local notation "Λ" => LaurentPolynomial ℤ

private abbrev aug := (LaurentPolynomial.T 1 : Λ) - 1

private theorem preimage {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (h : Surjective (fun x : Presented V => aug • x)) (c : Fin n → Λ) :
    ∃ w y : Fin n → Λ, (matrix V).mulVecLin y = c - aug • w := by
  let p : Submodule Λ (Fin n → Λ) := (matrix V).mulVecLin.range
  obtain ⟨x,hx⟩ := h (p.mkQ c)
  obtain ⟨w, hw⟩ := p.mkQ_surjective x
  have e : p.mkQ c = p.mkQ (aug • w) := by
    rw [map_smul,hw]
    exact hx.symm
  exact ⟨w,(Submodule.Quotient.eq p).mp e⟩

private def ev : Λ →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

private theorem ev_T : ev (LaurentPolynomial.T 1) = 1 := by
  simp [ev,LaurentPolynomial.eval₂_T]

private theorem evaluated {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (y : Fin n → Λ) (i : Fin n) :
    ev ((matrix V).mulVecLin y i) =
      (V - V.transpose).mulVec (fun j => ev (y j)) i := by
  change ev (∑ j, matrix V i j * y j) = ∑ j, (V i j - V j i) * ev (y j)
  simp only [matrix, map_sum, map_mul, map_sub, map_intCast, ev_T, one_mul, Int.cast_id]

/-- If multiplication by the augmentation parameter is onto on the presented
module, specializing its square presentation at one gives a unimodular
integer matrix. This applies to the column convention for Seifert matrices. -/
theorem skew_unit_of_surjective {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (h : Surjective (fun x : Presented V => ((LaurentPolynomial.T 1 : Λ) - 1) • x)) :
    IsUnit (V - V.transpose).det := by
  apply (V - V.transpose).isUnit_iff_isUnit_det.mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro v
  obtain ⟨w,y,hy⟩ := preimage V h (fun i => (v i : Λ))
  refine ⟨fun i => ev (y i), ?_⟩
  funext i
  rw [← evaluated V y i, hy]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, aug, map_sub, map_intCast, map_mul, ev_T, map_one, sub_self, zero_mul, sub_zero,
    Int.cast_id]

#print axioms skew_unit_of_surjective

end EmbeddedSurfaces.Geometry.KnotChoice.SeifertGeometry
