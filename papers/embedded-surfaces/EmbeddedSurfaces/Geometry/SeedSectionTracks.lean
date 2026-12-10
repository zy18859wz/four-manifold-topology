import EmbeddedSurfaces.Geometry.SeedDiskSection
import EmbeddedSurfaces.Geometry.SeedDiskItinerary

/-! Explicit basing of the global positive collar on the access region of
the cut surface. -/
noncomputable section
open Set Function Filter Topology Manifold ContinuousMap
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.SectionTracks
open DiskHistory DiskChart DiskTransport Rim RimIncidence OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (arcs : Fin g → LongArc) (s : ∀ i, Cutoff (arcs i)) (T : ∀ i, FramedTube (s i))

abbrev widths : Fin g → ℝ := fun i => (s i).d
local notation "O" => DiskAccess.outside p L (widths arcs s)
local notation "X" => DiskWhiskers.Exterior p L arcs
local notation "b₀" => DiskWhiskers.base p L arcs s
local notation "H" => DiskWhiskers.height arcs s
local notation "S" => DiskSection.sectionMap p L arcs s T

private def cap : C(O × Ioi (0:ℝ),X) := (DiskWhiskers.roof p L arcs s).comp
  ⟨fun v => v.1.val.val,continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)⟩

private def readColumn : C(O × Ioi (0:ℝ),X) := by
  refine ⟨fun v => ⟨liftAt p L v.1.val.val v.2.val,DiskSection.access_clear p L arcs s v.1.property v.2.property⟩,?_⟩
  apply Continuous.subtype_mk
  exact (Rim.puncture p L).symm.continuousOn.comp_continuous
    ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun _ => by simp)

private theorem height_pos : 0 < H := by
  have hr : 0 ≤ DiskTransport.maxRadius arcs :=
    Finset.sum_nonneg (fun j _ => zero_le_one.trans (Cutoff.exists_for (arcs j)).some.large)
  have hd := Finset.sum_nonneg (s:=Finset.univ) (f:=fun i => (s i).d) (fun i _ => (s i).hd.le)
  unfold DiskWhiskers.height; linarith

private def climb : (readColumn p L arcs s).Homotopy (cap p L arcs s) := by
  let h (q : unitInterval × O × Ioi (0:ℝ)) := q.2.2.val + q.1.val*(H-q.2.2.val)
  have hp (q : unitInterval × O × Ioi (0:ℝ)) : 0 < h q := by
    by_cases he : q.2.2.val ≤ H
    · exact q.2.2.property.trans_le (le_add_of_nonneg_right (mul_nonneg q.1.property.1 (sub_nonneg.mpr he)))
    · exact (height_pos arcs s).trans_le (by dsimp [h]; nlinarith only [mul_nonneg (sub_nonneg.mpr q.1.property.2) (sub_nonneg.mpr (not_le.mp he).le)])
  refine ⟨⟨fun q => readColumn p L arcs s (q.2.1,⟨h q,hp q⟩),?_⟩,?_,?_⟩
  · apply (readColumn p L arcs s).continuous.comp
    apply (continuous_fst.comp continuous_snd).prodMk
    apply Continuous.subtype_mk; dsimp [h]; fun_prop
  · intro q; apply Subtype.ext
    change liftAt p L _ (h (0,q)) = liftAt p L _ _
    simp [h]
  · intro q; apply Subtype.ext
    change liftAt p L _ (h (1,q)) = liftAt p L _ H
    simp [h]

private def across : (ContinuousMap.const _ b₀).Homotopy (cap p L arcs s) where
  toFun v := DiskWhiskers.roof p L arcs s (v.1.val • v.2.1.val.val)
  continuous_toFun := by fun_prop
  map_zero_left _ := by simp [DiskWhiskers.base]
  map_one_left _ := by simp [cap]

def cone : (ContinuousMap.const _ b₀).Homotopy (readColumn p L arcs s) :=
  (across p L arcs s).trans (climb p L arcs s).symm

theorem cone_trace (q : O) (r : Ioi (0:ℝ)) (v : unitInterval) :
    (((cone p L arcs s).evalAt (q,r)) v).val = DiskWhiskers.route p L arcs s q.val.val r.val v := by
  change ((across p L arcs s).trans (climb p L arcs s).symm (v,(q,r))).val = _
  rw [ContinuousMap.Homotopy.trans_apply]
  dsimp only [DiskWhiskers.route]
  split_ifs <;> rfl

private def toSection : C(O,X) := (S).comp ⟨Subtype.val,continuous_subtype_val⟩
private def atOne : C(O, O × Ioi (0:ℝ)) := (ContinuousMap.id _).prodMk (.const _ (⟨1,show (0:ℝ)<1 from one_pos⟩ : Ioi (0:ℝ)))

/-- The whiskers to the globally patched section form one homotopy on the
entire access region, including all the entrance and exit points. -/
def accessCone : (ContinuousMap.const _ b₀).Homotopy (toSection p L arcs s T) where
  toContinuousMap := ((cone p L arcs s).compContinuousMap (atOne p L arcs s)).toContinuousMap
  map_zero_left _ := (cone p L arcs s).map_zero_left _
  map_one_left q := ((cone p L arcs s).map_one_left _).trans (Subtype.ext
    (DiskSection.parallel_access p L arcs s T q.property 1).symm)

def accessWhisker (q : O) : Path b₀ (S q.val) := (accessCone p L arcs s T).evalAt q

theorem access_track {q q' : O} (a : Path q q') :
    Path.Homotopic.Quotient.mk (accessWhisker p L arcs s T q) ▷
      .mk ((a.map continuous_subtype_val).map (S).continuous) =
      .mk (accessWhisker p L arcs s T q') :=
  DiskWhiskers.coneTrack (accessCone p L arcs s T) a

private def triple {Y : Type*} [TopologicalSpace Y] {x y b : Y}
    (a : Path b x) (f : Path x y) (w : Path b y) :=
  toLoop (Path.Homotopic.Quotient.mk a ▷ .mk f ▷ (Path.Homotopic.Quotient.mk w).symm)

private theorem triple_congr {Y : Type*} [TopologicalSpace Y] {x y x' y' b : Y}
    (a : Path b x) (f : Path x y) (w : Path b y)
    (a' : Path b x') (f' : Path x' y') (w' : Path b y')
    (ea : ∀ v, a v = a' v) (ef : ∀ v, f v = f' v) (ew : ∀ v, w v = w' v) :
    triple a f w = triple a' f' w' := by
  have e : x=x' := a.target.symm.trans ((ea 1).trans a'.target)
  have h : y=y' := w.target.symm.trans ((ew 1).trans w'.target)
  subst x'; subst y'
  rw [Path.ext (funext ea),Path.ext (funext ef),Path.ext (funext ew)]

private theorem triple_slide {U Y : Type*} [TopologicalSpace U] [TopologicalSpace Y] {b : Y}
    {f g : C(U,Y)} (a : (ContinuousMap.const U b).Homotopy f) (c : f.Homotopy g)
    (w : (ContinuousMap.const U b).Homotopy g) {u v : U} (p : Path u v) :
    triple (a.evalAt u) (c.evalAt u) (w.evalAt u) = triple (a.evalAt v) (c.evalAt v) (w.evalAt v) := by
  have ca := DiskWhiskers.coneTrack a p
  have cw := DiskWhiskers.coneTrack w p
  have nc := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt c p)
  simp only [Path.Homotopic.Quotient.mk_trans] at nc
  unfold triple
  rw [← ca,← cw,rev_trans,Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (.mk (p.map f.continuous)),nc]
  simp [Path.Homotopic.Quotient.trans_assoc]

private def radius (i : Fin g) (v : unitInterval) : Ioi (0:ℝ) :=
  ⟨1+v.val*((s i).d-1),by
    have := (s i).large.trans (s i).hr.le
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg v.property.1 (sub_nonneg.mpr this))⟩

private theorem radius_le (i : Fin g) (v : unitInterval) : (radius arcs s i v).val ≤ (s i).d := by
  have hd := (s i).large.trans (s i).hr.le
  change 1+_ ≤ _; nlinarith only [mul_nonneg (sub_nonneg.mpr v.property.2) (sub_nonneg.mpr hd)]
private theorem radius_zero (i : Fin g) : (radius arcs s i 0).val = 1 := by simp [radius]
private theorem radius_one (i : Fin g) : (radius arcs s i 1).val = (s i).d := by simp [radius]

private def bandPoint (i : Fin g) (q : O) : C(unitInterval,O × Ioi (0:ℝ)) :=
  ⟨fun v => (q,radius arcs s i v),by apply continuous_const.prodMk; apply Continuous.subtype_mk; fun_prop⟩

private abbrev start (i : Fin g) (z : Circle) := DiskItinerary.entry p L (widths arcs s) i z
private abbrev finish (i : Fin g) (z : Circle) := DiskItinerary.exitPoint p L (widths arcs s) i z

private theorem station_height (i : Fin g) (z : Circle) (u h : ℝ) :
    block i p L (z,u,(h:ℂ)) = liftAt p L ((DiskAccess.annulus p L i).symm (z,u)).val h := by
  rw [DiskItinerary.coordinate,block_formula,Polar.block_real]; rfl

private def scale (i : Fin g) (v : unitInterval) : ℂ := (((radius arcs s i v).val / (s i).d : ℝ):ℂ)
private theorem scale_lt (i : Fin g) (v : unitInterval) : ‖scale arcs s i v‖ < 2 := by
  rw [scale,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos (radius arcs s i v).property (s i).hd)]
  have := (div_le_one (s i).hd).mpr (radius_le arcs s i v)
  linarith

private theorem mul_scale (i : Fin g) (v : unitInterval) :
    (s i).d • scale arcs s i v = ((radius arcs s i v).val : ℂ) := by
  rw [scale,Complex.real_smul,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  field_simp [(s i).hd.ne']

private def edgeMap (i : Fin g) (q : O) := (readColumn p L arcs s).comp (bandPoint p L arcs s i q)
private def whisk (i : Fin g) (q : O) : (ContinuousMap.const _ b₀).Homotopy (edgeMap p L arcs s i q) :=
  (cone p L arcs s).compContinuousMap (bandPoint p L arcs s i q)

/-- The actual product rectangle in the framed long-knot tube increases the
normal radius from the globally patched value to the full knot-slice parallel. -/
private def tubeRectangle (i : Fin g) (z : Circle) :
    (edgeMap p L arcs s i (start p L arcs s i z)).Homotopy (edgeMap p L arcs s i (finish p L arcs s i z)) := by
  let u := DiskItinerary.timeCoord (widths arcs s) i
  let q (w : unitInterval × unitInterval) : Slice := (u w.1,scale arcs s i w.2)
  have small (w : unitInterval × unitInterval) : q w ∈ (T i).tube.source := by
    rw [(T i).domain]; exact ⟨mem_univ _,by simpa [Metric.mem_ball] using scale_lt arcs s i w.2⟩
  have safe (w : unitInterval × unitInterval) : (T i).tube (q w) ∉ range (arcs i).arc :=
    (T i).avoids_arc _ (Complex.ofReal_ne_zero.mpr (div_pos (radius arcs s i w.2).property (s i).hd).ne')
      (scale_lt arcs s i w.2)
  refine ⟨⟨fun w => DiskWhiskers.sliceMap p L arcs i z ⟨_,safe w⟩,?_⟩,?_,?_⟩
  · apply (DiskWhiskers.sliceMap p L arcs i z).continuous.comp
    apply Continuous.subtype_mk
    apply (T i).tube.contMDiffOn_toFun.continuousOn.comp_continuous _ small
    dsimp [q,u,DiskItinerary.timeCoord,scale,radius]; fun_prop
  · intro v; apply Subtype.ext
    change block i p L (z,(T i).tube (u 0,scale arcs s i v)) = _
    have hu : u 0 = -(s i).d := by simp [u,DiskItinerary.timeCoord]
    rw [hu,(T i).ends _ (by simp [abs_of_pos (s i).hd]) _ (scale_lt arcs s i v),mul_scale]
    exact station_height p L i z _ _
  · intro v; apply Subtype.ext
    change block i p L (z,(T i).tube (u 1,scale arcs s i v)) = _
    have hu : u 1 = (s i).d := by simp [u,DiskItinerary.timeCoord]
    rw [hu,(T i).ends _ (by simp [abs_of_pos (s i).hd]) _ (scale_lt arcs s i v),mul_scale]
    exact station_height p L i z _ _

private theorem small_whisker (i : Fin g) (q : O) (v : unitInterval) :
    ((whisk p L arcs s i q).evalAt 0) v = accessWhisker p L arcs s T q v := by
  apply Subtype.ext
  change (((cone p L arcs s).evalAt (q,radius arcs s i 0)) v).val =
    (((cone p L arcs s).evalAt (q,⟨1,show (0:ℝ)<1 from one_pos⟩)) v).val
  rw [cone_trace,cone_trace,radius_zero]

private theorem full_whisker (i : Fin g) (q : O) (a : Annulus)
    (ha : q.val = (diskAnnulus i p L).symm a) (v : unitInterval) :
    ((whisk p L arcs s i q).evalAt 1) v = ((DiskWhiskers.whiskers p L arcs s i).evalAt a) v := by
  apply Subtype.ext
  change (((cone p L arcs s).evalAt (q,radius arcs s i 1)) v).val = _
  rw [cone_trace,DiskWhiskers.whisker_trace,radius_one,ha]

private theorem small_track (i : Fin g) (z : Circle) (v : unitInterval) :
    ((tubeRectangle p L arcs s T i z).evalAt 0) v =
      ((DiskItinerary.track p L (widths arcs s) i z).map (S).continuous) v := by
  apply Subtype.ext
  change block i p L (z,(T i).tube (DiskItinerary.timeCoord (widths arcs s) i v,scale arcs s i 0)) = _
  rw [scale,radius_zero]
  exact (DiskSection.section_annulus p L arcs s T i (z,DiskItinerary.timeCoord (widths arcs s) i v)).symm

private theorem full_track (i : Fin g) (z : Circle) (v : unitInterval) :
    ((tubeRectangle p L arcs s T i z).evalAt 1) v =
      (((T i).newCrossing 1).map (DiskWhiskers.sliceMap p L arcs i z).continuous) v := by
  apply Subtype.ext
  change block i p L (z,(T i).tube (DiskItinerary.timeCoord (widths arcs s) i v,scale arcs s i 1)) = _
  rw [scale,radius_one,div_self (s i).hd.ne']; rfl

/-- The section image of the actual, positively traversed intrinsic annular
arc, based using the access whiskers, equals its same-disk framed longitude
included at external angle one. Both end whiskers are fixed for all angles. -/
theorem based_crossing (i : Fin g) (z : Circle) :
    toLoop (Path.Homotopic.Quotient.mk (accessWhisker p L arcs s T (start p L arcs s i z)) ▷
      .mk ((DiskItinerary.track p L (widths arcs s) i z).map (S).continuous) ▷
      (Path.Homotopic.Quotient.mk (accessWhisker p L arcs s T (finish p L arcs s i z))).symm) =
      DiskWhiskers.knotMap p L arcs s i 1 (s i).d ((T i).constantLongitude 1) := by
  let a := whisk p L arcs s i (start p L arcs s i z)
  let w := whisk p L arcs s i (finish p L arcs s i z)
  let c := tubeRectangle p L arcs s T i z
  calc
    _ = triple (a.evalAt 0) (c.evalAt 0) (w.evalAt 0) :=
      (triple_congr _ _ _ _ _ _ (small_whisker p L arcs s T i _) (small_track p L arcs s T i z)
        (small_whisker p L arcs s T i _)).symm
    _ = triple (a.evalAt 1) (c.evalAt 1) (w.evalAt 1) := triple_slide a c w Path.id
    _ = DiskWhiskers.closeCrossing p L arcs s i z ((T i).newCrossing 1) :=
      triple_congr _ _ _ _ _ _
        (full_whisker p L arcs s i (start p L arcs s i z) (z,-(s i).d) rfl)
        (full_track p L arcs s T i z)
        (full_whisker p L arcs s i (finish p L arcs s i z) (z,(s i).d) rfl)
    _ = _ := DiskWhiskers.crossing_longitude p L arcs s i (T i) z (Path.refl 1)

end EmbeddedSurfaces.Geometry.Seed.SectionTracks

#print axioms EmbeddedSurfaces.Geometry.Seed.SectionTracks.access_track
#print axioms EmbeddedSurfaces.Geometry.Seed.SectionTracks.based_crossing
