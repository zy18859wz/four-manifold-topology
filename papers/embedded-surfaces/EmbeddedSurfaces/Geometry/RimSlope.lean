import EmbeddedSurfaces.Paper.OldIncidence
import EmbeddedSurfaces.Geometry.RimMeridian

/-! The external circle in the incidence diagram is a genuine radial push-off
of the surgery curve, with an explicit basepoint change between radii. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Rim.Cutoff
open RimIncidence OAI.AlgebraicTopology.VanKampen ContinuousMap Set
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)

/-- The positive real normal ray along the parametrized core of the old annulus. -/
def oldRay : C(Circle × Ioi (0:ℝ), OpenComplement F.parametrization) :=
  ⟨fun p => ⟨c.block (p.1,0,(p.2.val:ℂ)), by
      intro h
      obtain ⟨t,ht⟩ := (c.replace_mem_range_iff straightArc _).1 ((c.mem_range_straight _).2 h)
      have hz : (0:ℂ) = (p.2.val:ℂ) := congrArg Prod.snd ht
      exact (Complex.ofReal_ne_zero.mpr p.2.property.ne') hz.symm⟩, by
    apply Continuous.subtype_mk
    exact (continuousOn_univ.mp (c.block_full ▸ c.block.contMDiffOn_toFun.continuousOn)).comp
      (by fun_prop)⟩

def oldParallel (r : Ioi (0:ℝ)) : C(Circle, OpenComplement F.parametrization) :=
  (oldRay c).comp ((ContinuousMap.id _).prodMk (.const Circle r))

private theorem circle_pair :
    edge 1 1 (toLoop (.mk (turn.prod (Path.refl 1)))) =
      (1,Multiplicative.ofAdd (1:ℤ)) := by
  apply Prod.ext
  · exact (winding (1:Circle)).map_one
  · exact winding_turn

/-- The old slope is the loop at the cutoff radius, traced on the actual
positive-real parallel of the core, increasing in the external-circle parameter. -/
theorem oldSlope_parallel :
    toPathClass (oldSlope c s) = (Path.Homotopic.Quotient.mk (turn.map
      (oldTorus c s |>.comp ((ContinuousMap.id Circle).prodMk (.const Circle 1))).continuous)) := by
  unfold oldSlope oldEdge
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← circle_pair, MulEquiv.symm_apply_apply]
  rfl

theorem torus_parallel (z : Circle) :
    oldTorus c s (z,1) = oldParallel c ⟨s.d,s.hd⟩ z := by
  apply Subtype.ext
  change c.block (z,0,s.d • ((1:Circle):ℂ)) = c.block (z,0,(s.d:ℂ))
  simp [Complex.real_smul]

private def radii (r r' : Ioi (0:ℝ)) : Path r r' where
  toFun t := ⟨(1-t.val)*r.val + t.val*r'.val, by
    by_cases h : t.val = 1
    · simpa [h] using r'.property
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr (lt_of_le_of_ne t.property.2 h)) r.property)
        (mul_nonneg t.property.1 r'.property.le)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- Homotopy between any positive radii, remaining in the old exterior. -/
def slideParallel (r r' : Ioi (0:ℝ)) : (oldParallel c r).Homotopy (oldParallel c r') where
  toFun t := oldRay c (t.2, radii r r' t.1)
  continuous_toFun := (oldRay c).continuous.comp (continuous_snd.prodMk
    ((radii r r').continuous.comp continuous_fst))
  map_zero_left _ := by simp [oldParallel]
  map_one_left _ := by simp [oldParallel]

/-- The track of the positive real point gives the basing correction for the
change from the gluing radius to the chosen smaller section radius. -/
theorem parallel_slide_based (r r' : Ioi (0:ℝ)) :
    ((turn.map (oldParallel c r).continuous).trans ((slideParallel c r r').evalAt 1)).Homotopic
      (((slideParallel c r r').evalAt 1).trans (turn.map (oldParallel c r').continuous)) :=
  Path.Homotopic.map_trans_evalAt (slideParallel c r r') turn

end EmbeddedSurfaces.Geometry.Rim.Cutoff
