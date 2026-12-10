import EmbeddedSurfaces.Geometry.RimCrossing

/-! The radial deformation of the positive normal crossing of the straight
arc to the common shell. The endpoints remain fixed. -/
noncomputable section
open ContinuousMap Set
namespace EmbeddedSurfaces.Geometry.Rim.Cutoff
variable {k : LongArc} (s : Cutoff k)

private def radiusAt (t : unitInterval) : ℝ := 1 + (s.d-1)*(2*t.val-1)^2

private theorem one_le_radiusAt (t : unitInterval) : 1 ≤ s.radiusAt t := by
  have h : 1 ≤ s.d := by dsimp [d]; linarith [s.large]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))

private def straightPoint (u r : ℝ) (z : Circle) (hr : 0 < r) : RimShell.Straight :=
  ⟨(u,r • (z:ℂ)), smul_ne_zero hr.ne' z.coe_ne_zero⟩

/-- A positive normal parallel of the old straight arc; its radius is one at
the center and d at the endpoints. -/
def oldCrossingParallel (z : Circle) : Path (RimShell.intoStraight s.radius (s.rimCircle (-s.d) z))
    (RimShell.intoStraight s.radius (s.rimCircle s.d z)) where
  toFun t := straightPoint ((1-t.val)*(-s.d)+t.val*s.d) (s.radiusAt t) z
    (zero_lt_one.trans_le (s.one_le_radiusAt t))
  continuous_toFun := by apply Continuous.subtype_mk; dsimp [straightPoint,radiusAt]; fun_prop
  source' := by apply Subtype.ext; simp [straightPoint,radiusAt,rimCircle,RimShell.intoStraight]
  target' := by apply Subtype.ext; simp [straightPoint,radiusAt,rimCircle,RimShell.intoStraight]; ring

/-- A homotopy relative to both endpoints, in the old unknotted slice
complement, from the normal parallel to the chosen crossing in the shell. -/
def pushOldToShell (z : Circle) :
    (s.oldCrossingParallel z).Homotopy (((s.sweepShell (-s.d) s.d).evalAt z).map
      (RimShell.intoStraight s.radius).continuous) where
  toFun p := straightPoint ((1-p.2.val)*(-s.d)+p.2.val*s.d)
    ((1-p.1.val)*s.radiusAt p.2 + p.1.val*s.d) z (by
      have h₁ := mul_le_mul_of_nonneg_left (s.one_le_radiusAt p.2) (sub_nonneg.mpr p.1.property.2)
      have hd : 1 ≤ s.d := by dsimp [d]; linarith [s.large]
      have h₂ := mul_le_mul_of_nonneg_left hd p.1.property.1
      linarith)
  continuous_toFun := by apply Continuous.subtype_mk; dsimp [straightPoint,radiusAt]; fun_prop
  map_zero_left t := by apply Subtype.ext; simp [straightPoint,oldCrossingParallel]
  map_one_left t := by
    apply Subtype.ext
    change (_,_) = ((1-t.val)*(-s.d)+t.val*s.d,s.d • (z:ℂ))
    simp
  prop' t x hx := by
    rcases hx with rfl | hx
    · apply Subtype.ext
      change (_,_) = ((1-(0:unitInterval).val)*(-s.d)+(0:unitInterval).val*s.d, s.radiusAt 0 • (z:ℂ))
      simp [radiusAt]
      ring_nf
    · have h1 : x = 1 := hx
      subst x
      apply Subtype.ext
      change (_,_) = ((1-(1:unitInterval).val)*(-s.d)+(1:unitInterval).val*s.d, s.radiusAt 1 • (z:ℂ))
      simp [radiusAt]
      ring_nf

end EmbeddedSurfaces.Geometry.Rim.Cutoff
