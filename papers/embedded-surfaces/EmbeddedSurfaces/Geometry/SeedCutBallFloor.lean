import EmbeddedSurfaces.Geometry.SeedCutBall

/-! The cut solid is exactly a vertical interval thickening of the compact
cut planar floor. -/
noncomputable section
open Set Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed.CutBall

def floor (g : ℕ) : Set (domain g × (Fin g → Bank)) := {p | ∀ j : Fin g,
  |(p.2 j:ℝ)| = height p.1.val.2 ∧ 0 ≤ (p.1.val.1-center j)*(p.2 j:ℝ)}

theorem floor_closed (g : ℕ) : IsClosed (floor g) := by
  have h : floor g = ⋂ j : Fin g, {p : domain g × (Fin g → Bank) |
      |(p.2 j:ℝ)| = height p.1.val.2} ∩
      {p : domain g × (Fin g → Bank) | 0 ≤ (p.1.val.1-center j)*(p.2 j:ℝ)} := by
    ext; simp [floor]
  rw [h]; apply isClosed_iInter; intro j
  apply IsClosed.inter
  · apply isClosed_eq <;> (try unfold height) <;> fun_prop
  · apply isClosed_le continuous_const; fun_prop

instance (g : ℕ) : CompactSpace (floor g) := by
  let : CompactSpace (domain g) := isCompact_iff_compactSpace.mp (domain_compact g)
  exact isCompact_iff_compactSpace.mp (floor_closed g).isCompact

/-- Vertical intervals collapse exactly when their radius vanishes. -/
def thickening {Y : Type*} (h : Y → ℝ) : Set (Y × ℝ) := {q | |q.2| ≤ h q.1}

def verticalHeight (g : ℕ) : C(floor g,ℝ) :=
  ⟨fun q => Real.sqrt (profile g q.val.1.val),
    Real.continuous_sqrt.comp ((profile_smooth g).continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))⟩

def planarPoint {g : ℕ} (p : model g) : floor g := by
  have h := p.val.1.property
  change p.val.1.val.2.2^2-profile g (xy p.val.1.val) ≤ 0 at h
  exact ⟨(⟨xy p.val.1.val,(profile_nonneg_iff g _).mp ((sq_nonneg _).trans (sub_nonpos.mp h))⟩,p.val.2),p.property⟩

theorem planarPoint_continuous (g : ℕ) : Continuous (@planarPoint g) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk _ (continuous_snd.comp continuous_subtype_val)
  apply Continuous.subtype_mk
  exact (by unfold xy; fun_prop : Continuous xy).comp
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

/-- This is an equality of the vertical coordinates, including zero fiber
heights where division by the profile would be ill-defined. -/
def verticalEquiv (g : ℕ) : model g ≃ₜ thickening (verticalHeight g) where
  toFun p := ⟨(planarPoint p,p.val.1.val.2.2),by
    have h := p.val.1.property
    change p.val.1.val.2.2^2-profile g (xy p.val.1.val) ≤ 0 at h
    change |p.val.1.val.2.2| ≤ √(profile g (xy p.val.1.val))
    apply Real.le_sqrt_of_sq_le; rw [sq_abs]; exact sub_nonpos.mp h⟩
  invFun q := ⟨(⟨point q.val.1.val.1.val q.val.2,by
    have h := q.property
    change |q.val.2| ≤ √(profile g q.val.1.val.1.val) at h
    change q.val.2^2-profile g q.val.1.val.1.val ≤ 0
    have hs := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr h
    simpa [Real.sq_sqrt ((profile_nonneg_iff _ _).mpr q.val.1.val.1.property)] using (sub_nonpos.mpr hs)⟩,
    q.val.1.val.2),q.val.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; apply Continuous.prodMk (planarPoint_continuous g); fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; apply Continuous.prodMk
                          · apply Continuous.subtype_mk; unfold point; fun_prop
                          · fun_prop

end EmbeddedSurfaces.Geometry.Seed.CutBall
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.verticalEquiv
