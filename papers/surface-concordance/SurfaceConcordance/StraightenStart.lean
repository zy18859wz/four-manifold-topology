import SurfaceConcordance.StraightenInput

/-! Start at the prescribed unmodified homotopy, insert the collars,
and follow the actual relative perturbation while turning on the height.
No level condition on the intermediate perturbation is needed. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Filter Topology
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f g : C(S,X)}

/-- The recollaring homotopy with the circle and clock coordinates attached. -/
def collarCircle (H : f.Homotopy g) :
    ContinuousMap.HomotopyRel (circleStart H) (circleStart (collaredPrescription H)) (circleEnds S) where
  toFun w := (((collarRelative H) (w.1,w.2.2,w.2.1),0),w.2.2)
  continuous_toFun :=
    (((collarRelative H).continuous.comp (continuous_fst.prodMk
       (continuous_snd.snd.prodMk continuous_snd.fst))).prodMk continuous_const).prodMk continuous_snd.snd
  map_zero_left u := Prod.ext (Prod.ext ((collarRelative H).apply_zero (u.2,u.1)) rfl) rfl
  map_one_left u := Prod.ext (Prod.ext ((collarRelative H).apply_one (u.2,u.1)) rfl) rfl
  prop' r u hu := Prod.ext (Prod.ext ((collarRelative H).eq_fst r (x:=(u.2,u.1)) hu) rfl) rfl

/-- A deformation of the given track and linear interpolation of the
added height yield a relative homotopy of cylinder maps. -/
theorem circleStart_to_raised (H : f.Homotopy g) (A : Track f g)
    (relA : RelEnds (prescribedTrack H) A) (h : C(S × I,ℝ))
    (hb : ∀ z, h (z,0) = 0) (ht : ∀ z, h (z,1) = 0) :
    ContinuousMap.HomotopicRel (circleStart H) (Raised.circleMap A.map h) (circleEnds S) := by
  obtain ⟨T,c,t0,t1⟩ := relA
  apply ContinuousMap.HomotopicRel.trans (g:=circleStart (collaredPrescription H)) ⟨collarCircle H⟩
  refine ⟨{
    toFun := fun w => ((((T w.1).map w.2).1, ↑((w.1 : ℝ) * h w.2)), ((T w.1).map w.2).2)
    continuous_toFun := (c.fst.prodMk ((AddCircle.isCoveringMap_coe (1:ℝ)).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul (h.continuous.comp continuous_snd)))).prodMk c.snd
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · rintro ⟨z,t⟩
    simp [t0,prescribedTrack_map,circleStart]
  · intro u
    simp [t1,Raised.circleMap]
  · rintro r ⟨z,t⟩ ht'
    change ((((T r).map (z,t)).1, (↑((r : ℝ) * h (z,t)) : AddCircle (1:ℝ))), ((T r).map (z,t)).2) =
      ((collaredPrescription H (t,z),0),t)
    rcases (show t = 0 ∨ t = 1 from ht') with rfl | rfl
    · simp [(T r).bottom.self_of_nhds z,hb]
    · simp [(T r).top.self_of_nhds z,ht]
end SurfaceConcordance.Geometric
