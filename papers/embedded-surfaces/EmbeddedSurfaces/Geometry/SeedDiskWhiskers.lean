import EmbeddedSurfaces.Geometry.SeedDiskConnector
import EmbeddedSurfaces.Geometry.RimFraming

/-! Simultaneous whiskers for the disk surgeries of Section 4, in the actual
complement of the preliminary surface. All disks and both sides of a disk
use one basepoint on a horizontal plane in stereographic coordinates. -/

noncomputable section
open Set Function Topology Manifold ContinuousMap
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.DiskWhiskers
open DiskHistory DiskChart DiskTransport Rim RimIncidence OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (arcs : Fin g → LongArc) (s : ∀ i, Cutoff (arcs i))

abbrev Exterior := OpenComplement (preliminary p L arcs)

/-- A single height works for all disks, even with independently chosen cutoffs. -/
def height := maxRadius arcs + (∑ i, (s i).d) + 1

private theorem high : maxRadius arcs < height arcs s := by
  have := Finset.sum_nonneg (s := Finset.univ) (f := fun i => (s i).d)
    (fun i _ => (s i).hd.le)
  unfold height
  linarith

private theorem above (i : Fin g) : (s i).d ≤ height arcs s := by
  have := Finset.single_le_sum (f := fun i => (s i).d)
    (fun i _ => (s i).hd.le) (Finset.mem_univ i)
  have : 0 ≤ maxRadius arcs :=
    Finset.sum_nonneg (fun j _ => zero_le_one.trans (Cutoff.exists_for (arcs j)).some.large)
  unfold height
  linarith

/-- The whole horizontal plane lies in the complement. -/
def roof : C(Space, Exterior p L arcs) := by
  refine ⟨fun x => ⟨liftAt p L x (height arcs s),
    above_stage p L arcs _ (List.nodup_finRange g) x _ (high arcs s)⟩,?_⟩
  apply Continuous.subtype_mk
  exact (Rim.puncture p L).symm.continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ => by simp)

def base : Exterior p L arcs := roof p L arcs s 0

/-- The inclusion of the entire local product in the terminal exterior. -/
def piece (i : Fin g) : C(Circle × Cutoff.SliceExterior (arcs i), Exterior p L arcs) := by
  refine ⟨fun z => ⟨block i p L (z.1,z.2.val),
    fun ha => z.2.property ((preliminary_inside p L arcs i _).mp ha)⟩,?_⟩
  apply Continuous.subtype_mk
  apply (continuousOn_univ.mp (block_full i p L ▸ (block i p L).contMDiffOn_toFun.continuousOn)).comp
  exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

private def spatial (i : Fin g) : C(Circle × ℝ,Space) := by
  let a : C(Circle × ℝ,Space) := ⟨fun z => (Polar.beta (band i) z.2, (z.1:ℂ).re,(z.1:ℂ).im),
    (((Polar.beta (band i)).continuousOn.comp_continuous continuous_snd
      (fun _ => by simp [Polar.beta])).prodMk
      ((Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst))))⟩
  refine ⟨fun z => forward i (a z), ?_⟩
  apply (chart i).contMDiffOn_toFun.continuousOn.comp_continuous a.continuous
  intro z
  have hv := band_mem i z.1 _ 0 (Polar.beta_mem (band_pos i) z.2)
    (Metric.mem_ball_self (band_pos i))
  simpa [a,polarRow] using hv

private theorem block_vertical (i : Fin g) (z : Circle × ℝ) (r : ℝ) :
    block i p L (z.1,z.2,(r:ℂ)) = liftAt p L (spatial i z) r := by
  rw [block_formula,Polar.block_real]
  rfl

private abbrev shell (i : Fin g) (u : ℝ) := (s i).shellInclusion ((s i).rimCircle u 1)

/-- The positive real parallel at every external angle and axial coordinate. -/
def shellMap (i : Fin g) : C(Circle × ℝ,Exterior p L arcs) := by
  refine (piece p L arcs i).comp ⟨fun z => (z.1,shell arcs s i z.2),?_⟩
  apply continuous_fst.prodMk
  apply Continuous.subtype_mk
  exact continuous_snd.prodMk continuous_const

private def top (i : Fin g) := (roof p L arcs s).comp (spatial i)

private def climb (i : Fin g) : (shellMap p L arcs s i).Homotopy (top p L arcs s i) := by
  let r (t : unitInterval) := (s i).d + t.val*(height arcs s - (s i).d)
  have hr (t : unitInterval) : (s i).d ≤ r t :=
    le_add_of_nonneg_right (mul_nonneg t.property.1 (sub_nonneg.mpr (above arcs s i)))
  have safe (q : unitInterval × (Circle × ℝ)) :
      (q.2.2, ((r q.1 : ℝ):ℂ)) ∉ range (arcs i).arc := by
    apply ((arcs i).off_axis_iff (s i).large (s i).bounded _).mpr
    · exact Complex.ofReal_ne_zero.mpr ((s i).hd.trans_le (hr q.1)).ne'
    · apply (s i).hr.trans_le
      exact (hr q.1).trans ((le_abs_self _).trans (by simp [Prod.norm_def,Real.norm_eq_abs]))
  refine ⟨⟨fun q => piece p L arcs i (q.2.1,⟨_,safe q⟩),?_⟩,?_,?_⟩
  · apply (piece p L arcs i).continuous.comp
    apply (continuous_fst.comp continuous_snd).prodMk
    apply Continuous.subtype_mk
    dsimp [r]; fun_prop
  · intro z; apply Subtype.ext
    change block i p L (z.1,z.2,((r 0 : ℝ):ℂ)) = block i p L (z.1,z.2,(s i).d • ((1:Circle):ℂ))
    simp [r,Complex.real_smul]
  · intro z; apply Subtype.ext
    change block i p L (z.1,z.2,((r 1 : ℝ):ℂ)) = liftAt p L (spatial i z) (height arcs s)
    simpa [r] using block_vertical p L i z (height arcs s)

private def across (i : Fin g) : (ContinuousMap.const _ (base p L arcs s)).Homotopy (top p L arcs s i) where
  toFun q := roof p L arcs s (q.1.val • spatial i q.2)
  continuous_toFun := (roof p L arcs s).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).smul ((spatial i).continuous.comp continuous_snd))
  map_zero_left z := by simp [base]
  map_one_left z := by simp [top]

/-- Cross the common high plane and descend through the positive radial
shell. Continuity in the two collar coordinates supplies an actual rectangle
for every path along the disk annulus. -/
def whiskers (i : Fin g) :
    (ContinuousMap.const _ (base p L arcs s)).Homotopy (shellMap p L arcs s i) :=
  (across p L arcs s i).trans (climb p L arcs s i).symm


/-- The ambient trace of a roof-to-column path in the chosen
piecewise-linear parametrization. -/
def route (x : Space) (h : ℝ) (t : unitInterval) : StandardSphere 4 :=
  if t.val ≤ 1/2 then liftAt p L ((2*t.val) • x) (height arcs s)
  else liftAt p L x (h + (1 - (2*t.val-1))*(height arcs s-h))

private theorem spatial_source (i : Fin g) (a : Annulus) :
    spatial i a = ((diskAnnulus i p L).symm a).val := by
  have h : roundMap p L g ((diskAnnulus i p L).symm a) = block i p L (a.1,a.2,((0:ℝ):ℂ)) :=
    annulusOfBlock_inverse ..
  rw [block_vertical p L i a 0] at h
  exact (congrArg Prod.fst ((Rim.puncture p L).symm.injOn (by simp) (by simp) h)).symm

theorem whisker_trace (i : Fin g) (a : Annulus) (t : unitInterval) :
    (((whiskers p L arcs s i).evalAt a) t).val =
      route p L arcs s ((diskAnnulus i p L).symm a).val (s i).d t := by
  rw [← spatial_source p L i a]
  change ((across p L arcs s i).trans (climb p L arcs s i).symm (t,a)).val = _
  rw [ContinuousMap.Homotopy.trans_apply]
  dsimp only [route]
  split_ifs with ht
  · rfl
  · exact block_vertical p L i a _

theorem coneTrack {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y] {b : Y}
    {f : C(A,Y)} (H : (ContinuousMap.const A b).Homotopy f) {x y : A} (a : Path x y) :
    Path.Homotopic.Quotient.mk (H.evalAt x) ▷ .mk (a.map f.continuous) = .mk (H.evalAt y) := by
  have h := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H a)
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans] at h
  have he : a.map (ContinuousMap.const A b).continuous = Path.refl b := rfl
  rw [he] at h
  exact h.symm.trans (Path.Homotopic.Quotient.refl_trans _)

/-- A path in the outside shell closes to the trivial loop when its
two endpoints are connected to the common roof by the specified whiskers. -/
theorem shell_track (i : Fin g) {z z' : Circle × ℝ} (a : Path z z') :
    Path.Homotopic.Quotient.mk ((whiskers p L arcs s i).evalAt z) ▷
      .mk (a.map (shellMap p L arcs s i).continuous) =
      .mk ((whiskers p L arcs s i).evalAt z') :=
  coneTrack (whiskers p L arcs s i) a

def sliceMap (i : Fin g) (z : Circle) : C(Cutoff.SliceExterior (arcs i),Exterior p L arcs) :=
  (piece p L arcs i).comp ((ContinuousMap.const _ z).prodMk (ContinuousMap.id _))

/-- The based knot-group map follows one of the simultaneous roof whiskers,
then uses the actual inclusion at external angle z. -/
def knotMap (i : Fin g) (z : Circle) (u : ℝ) :
    Loops (Cutoff.SliceExterior (arcs i)) (shell arcs s i u) →* Loops _ (base p L arcs s) :=
  mapBasedLoops (sliceMap p L arcs i z) (.mk ((whiskers p L arcs s i).evalAt (z,u)))

private def angleHomotopy (i : Fin g) {z z' : Circle} (a : Path z z') :
    (sliceMap p L arcs i z).Homotopy (sliceMap p L arcs i z') where
  toFun q := piece p L arcs i (a q.1,q.2)
  continuous_toFun := (piece p L arcs i).continuous.comp ((a.continuous.comp continuous_fst).prodMk continuous_snd)
  map_zero_left _ := by simp [sliceMap]
  map_one_left _ := by simp [sliceMap]

private theorem rectMaps {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (H : f.Homotopy g) {b : X} {q : Y}
    (r : Arrow q (f b)) (t : Arrow q (g b))
    (h : r ▷ .mk (H.evalAt b) = t) : mapBasedLoops f r = mapBasedLoops g t := by
  apply MonoidHom.ext; intro x
  have e := Based.homotopy H b t x
  have eqn : t ▷ (Path.Homotopic.Quotient.mk (H.evalAt b)).symm = r := by
    rw [← h,Path.Homotopic.Quotient.trans_assoc]; simp
  simpa only [eqn] using e

/-- Equality as homomorphisms, with one common basepoint. In particular the
two positively crossed halves of a local disk annulus can be based at
different external angles without conjugating the output. -/
theorem knotMap_angle (i : Fin g) (z z' : Circle) (u : ℝ) :
    knotMap p L arcs s i z u = knotMap p L arcs s i z' u := by
  let a := PathConnectedSpace.somePath z z'
  exact rectMaps (angleHomotopy p L arcs i a) _ _
    (shell_track p L arcs s i (a.prod (Path.refl u)))

private def alongAxis (i : Fin g) (z : Circle) : Path (z,-(s i).d) (z,(s i).d) where
  toFun t := (z,(1-t.val)*(-(s i).d) + t.val*(s i).d)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private theorem shell_cross (i : Fin g) (z : Circle) :
    Path.Homotopic.Quotient.mk ((whiskers p L arcs s i).evalAt (z,-(s i).d)) ▷
      (Path.Homotopic.Quotient.mk (FramedTube.oldCrossing (s := s i) 1)).map
        (sliceMap p L arcs i z) = .mk ((whiskers p L arcs s i).evalAt (z,(s i).d)) :=
  shell_track p L arcs s i (alongAxis arcs s i z)

/-- Close any actual crossing of the local knot piece with the specified
entry and exit whiskers. -/
def closeCrossing (i : Fin g) (z : Circle)
    (a : Path (shell arcs s i (-(s i).d)) (shell arcs s i (s i).d)) : Loops _ (base p L arcs s) :=
  toLoop (.mk ((whiskers p L arcs s i).evalAt (z,-(s i).d)) ▷
    (Path.Homotopic.Quotient.mk a).map (sliceMap p L arcs i z) ▷
    (Path.Homotopic.Quotient.mk ((whiskers p L arcs s i).evalAt (z,(s i).d))).symm)

/-- Closing the old shell crossing gives the identity in the terminal
exterior even in the presence of all the other replacements. -/
theorem closed_old (i : Fin g) (z : Circle) :
    closeCrossing p L arcs s i z (FramedTube.oldCrossing (s := s i) 1) = 1 := by
  unfold closeCrossing
  rw [← Path.Homotopic.Quotient.trans_assoc,shell_cross]; simp

/-- Insertion for a variable-angle parallel. The correction is a loop in the
actual knot slice included at the indicated exit, with no free conjugator. -/
theorem crossing_longitude (i : Fin g) (T : FramedTube (s i)) (z : Circle)
    (a : Path (1:Circle) 1) :
    closeCrossing p L arcs s i z (diagonalPath T.sweepNew a) =
      knotMap p L arcs s i 1 (s i).d (T.twistedLongitude a) := by
  rw [← knotMap_angle p L arcs s i z 1]
  apply toPathClass_injective
  unfold knotMap
  rw [toPathClass_mapBasedLoops]
  unfold FramedTube.twistedLongitude
  simp only [closeCrossing,toPathClass_toLoop,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm,map_trans,map_rev]
  rw [← shell_cross p L arcs s i z]
  simp [Path.Homotopic.Quotient.trans_assoc]

/-- The based loops using any two external angles agree with the same
included, character-zero longitude for the unique integer normalization. -/
theorem normalized_pair (i : Fin g) (T : FramedTube (s i))
    (χ : Loops _ (FramedTube.endCircle (s i) 1) →* Zc)
    (hm : χ (meridian (FramedTube.endCircle (s i)) 1) = .ofAdd 1) (z z' : Circle) :
    let a := Cutoff.turns (T.zeroTwist χ)
    let ℓ := T.twistedLongitude a
    χ ℓ = 1 ∧ closeCrossing p L arcs s i z (diagonalPath T.sweepNew a) =
      knotMap p L arcs s i 1 (s i).d ℓ ∧
      closeCrossing p L arcs s i z' (diagonalPath T.sweepNew a) =
      knotMap p L arcs s i 1 (s i).d ℓ := by
  exact ⟨(T.zeroTwist_unique χ hm _).mpr rfl,
    crossing_longitude p L arcs s i T z _,crossing_longitude p L arcs s i T z' _⟩

end EmbeddedSurfaces.Geometry.Seed.DiskWhiskers

#print axioms EmbeddedSurfaces.Geometry.Seed.DiskWhiskers.whiskers
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskWhiskers.shell_track
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskWhiskers.knotMap_angle
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskWhiskers.closed_old
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskWhiskers.crossing_longitude
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskWhiskers.normalized_pair
