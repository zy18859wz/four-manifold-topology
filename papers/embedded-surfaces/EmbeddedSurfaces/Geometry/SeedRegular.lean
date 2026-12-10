import EmbeddedSurfaces.Geometry.SeedPlanar

/-! Regularity of every zero, including both boundary seams of the double. -/
noncomputable section
open Set Function Topology Manifold
open scoped BigOperators ContDiff
namespace EmbeddedSurfaces.Geometry.Seed

private theorem transverse {f : Space → ℝ} {p : Space} (hf : ContDiff ℝ ∞ f)
    {γ : ℝ → Space} (hγ : DifferentiableAt ℝ γ 0) (hbase : γ 0 = p)
    {a : ℝ} (hn : a ≠ 0) (h : HasDerivAt (f ∘ γ) a 0) : fderiv ℝ f p ≠ 0 := by
  intro hh
  have H := (hf.differentiable (by simp) p).hasFDerivAt
  rw [hh,← hbase] at H
  have hd := H.comp_hasDerivAt 0 hγ.hasDerivAt
  exact hn (h.unique hd)

private def circleFactor (c r : ℝ) (p : Plane) := (p.1-c)^2+p.2^2-r^2
private def radial (p : Plane) (c t : ℝ) : Plane := (c+(1+t)*(p.1-c),(1+t)*p.2)

private theorem circle_transverse {g : ℕ} {p : Plane} {c r : ℝ} (hr : 0 < r)
    (hz : circleFactor c r p = 0) {C : Plane → ℝ} (hC : ContDiff ℝ ∞ C) (hn : C p ≠ 0)
    (hf : ∀ q, profile g q = circleFactor c r q * C q) :
    fderiv ℝ (level g) (point p 0) ≠ 0 := by
  let γ := fun t : ℝ => point (radial p c t) 0
  have h0 : radial p c 0 = p := by simp [radial]
  have ha : (p.1-c)^2+p.2^2 = r^2 := sub_eq_zero.mp hz
  have hrad (t : ℝ) : circleFactor c r (radial p c t) = ((1+t)^2-1)*r^2 := by
    unfold circleFactor radial
    dsimp only
    linear_combination (1+t)^2*ha
  have he (t : ℝ) : (level g ∘ γ) t = -((1+t)^2-1)*(r^2*C (radial p c t)) := by
    change 0^2-profile g (radial p c t) = _
    rw [hf,hrad]; ring
  have hd : DifferentiableAt ℝ (fun t => r^2*C (radial p c t)) 0 := by
    have hC' := hC.differentiable (by simp)
    unfold radial; fun_prop
  have hk : HasDerivAt (fun t : ℝ => -((1+t)^2-1)) (-2) 0 := by
    convert (((((hasDerivAt_id (0:ℝ)).const_add 1).pow 2).sub_const 1).neg) using 1 <;> norm_num <;> (funext t; change _ = -((1+t)^2-1); ring)
  apply transverse (level_smooth g) (γ := γ) (by unfold γ point radial; fun_prop) (by simp [γ,h0])
    (a := -2*(r^2*C p)) (by exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ hr.ne') hn))
  rw [funext he]
  simpa [h0] using hk.fun_mul hd.hasDerivAt

/-- The defining differential is nonzero on the entire surface. Away from
the seams one uses the vertical derivative. At a seam one differentiates
the unique vanishing boundary-circle factor in its radial direction. -/
theorem regular (g : ℕ) (p : Space) (hp : p ∈ surface g) : fderiv ℝ (level g) p ≠ 0 := by
  by_cases hz : p.2.2 = 0
  · let q := xy p
    have hp' : p = point q 0 := by rw [← hz]; rfl
    rw [hp']
    have he : profile g q = 0 := by
      change p.2.2^2-profile g q=0 at hp
      rw [hz] at hp; linarith
    rcases mul_eq_zero.mp (show outer g q * ∏ i : Fin g, hole i q = 0 from he) with ho | hh
    · have hi (i : Fin g) : 0 < hole i q := by
        by_contra! h
        linarith [hole_inside h]
      apply circle_transverse (c := 0) (r := radius g) (C := fun q => -(∏ i : Fin g, hole i q))
        (radius_pos g) (by unfold circleFactor; unfold outer at ho; simp; linarith)
      · unfold hole; fun_prop
      · exact neg_ne_zero.mpr (Finset.prod_pos (fun i _ => hi i)).ne'
      · intro q; unfold profile circleFactor outer; ring
    · obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hh
      let C := fun p : Plane => outer g p * ∏ j ∈ Finset.univ.erase i, hole j p
      have hc : 0 < C q := mul_pos (hole_inside hi.le) (Finset.prod_pos (fun j hj =>
        hole_separation (Finset.ne_of_mem_erase hj).symm hi.le))
      apply circle_transverse (c := center i) (r := 1) (C := C) one_pos (by simpa [circleFactor,hole] using hi)
        (by unfold C outer hole; fun_prop) hc.ne'
      intro q
      rw [profile,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      change _ = circleFactor (center i) 1 q * (outer g q * _)
      simp only [hole,circleFactor,one_pow]
      ring
  · let γ := fun t : ℝ => (p.1,p.2.1,p.2.2+t)
    apply transverse (level_smooth g) (γ := γ) (by unfold γ; fun_prop) (by simp [γ])
      (a := 2*p.2.2) (mul_ne_zero (by norm_num) hz)
    change HasDerivAt (fun t : ℝ => (p.2.2+t)^2-profile g (xy p)) (2*p.2.2) 0
    convert (((hasDerivAt_id (0:ℝ)).const_add p.2.2).pow 2).sub_const (profile g (xy p)) using 1 <;> simp

theorem differential_surjective (g : ℕ) (p : Space) (hp : p ∈ surface g) :
    Surjective (fderiv ℝ (level g) p) := by
  let L := fderiv ℝ (level g) p
  have h : ∃ v, L v ≠ 0 := by
    by_contra! hn
    exact regular g p hp (ContinuousLinearMap.ext hn)
  obtain ⟨v,hv⟩ := h
  intro y
  refine ⟨(y / L v) • v,?_⟩
  change L _ = y
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]

end EmbeddedSurfaces.Geometry.Seed
