import EmbeddedSurfaces.Geometry.SeedDiskHistory
import EmbeddedSurfaces.Geometry.RimDisjointMeridian

/-! A common basing path between different disk meridians in the stereographic
coordinates of each stage. A sufficiently high affine plane misses every
earlier replacement, including excursions by the knotted arcs. -/

noncomputable section
open Set Function Topology Manifold ContinuousMap
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.DiskTransport
open DiskHistory DiskChart Rim RimIncidence Rim.DisjointMeridian OAI.AlgebraicTopology.VanKampen

variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four) (arcs : Fin g → LongArc)
  (l : List (Fin g)) (hl : l.Nodup)
/-- A simultaneous upper bound on the absolute height of any altered arc. -/
def maxRadius : ℝ := ∑ q, (Cutoff.exists_for (arcs q)).some.radius
private theorem radius_le (q : Fin g) : (Cutoff.exists_for (arcs q)).some.radius ≤ maxRadius arcs :=
  Finset.single_le_sum (f := fun q => (Cutoff.exists_for (arcs q)).some.radius)
    (fun j _ => zero_le_one.trans (Cutoff.exists_for (arcs j)).some.large) (Finset.mem_univ q)
private theorem max_nonneg : 0 ≤ maxRadius arcs :=
  Finset.sum_nonneg (fun j _ => zero_le_one.trans (Cutoff.exists_for (arcs j)).some.large)

/-- The point of the four-sphere with the given spatial coordinates and height. -/
def liftAt (x : Space) (h : ℝ) := (Rim.puncture p L).symm (x,h)

private theorem coordHeight (q : Fin g) (a : Block) (x : Space) (h : ℝ)
    (he : block q p L a = liftAt p L x h) : a.2.2.re = h :=
  congrArg Prod.snd ((Rim.puncture p L).symm.injOn (by simp) (by simp) he)

include hl in
theorem above_stage (x : Space) (h : ℝ) (hh : maxRadius arcs < h) :
    liftAt p L x h ∉ range (stage p L arcs l) := by
  intro hx
  by_cases inside : ∃ j ∈ l, liftAt p L x h ∈ (block j p L).target
  · obtain ⟨j,hj,hxj⟩ := inside
    let a := (block j p L).symm (liftAt p L x h)
    have eqn : block j p L a = liftAt p L x h := (block j p L).right_inv hxj
    obtain ⟨u,hu⟩ := (processed p L arcs hl hj a).mp (eqn ▸ hx)
    have e : ((arcs j).arc u).2.re = h := (congrArg (fun z : Slice => z.2.re) hu).trans (coordHeight p L j a x h eqn)
    by_cases hb : |u| ≤ 1
    · have bnd := (Cutoff.exists_for (arcs j)).some.bounded u hb
      exact (not_le.mpr hh) (e ▸ ((Complex.re_le_norm _).trans ((le_max_right _ _).trans (bnd.trans (radius_le arcs j)))))
    · rw [(arcs j).straightOutside _ (le_of_not_ge hb)] at e
      exact ((max_nonneg arcs).trans_lt hh).ne' e.symm
  · have old := (Bare.iterate_range_outside (fun j => block j p L) arcs (roundMap p L g) l
        (fun j _ => block_full j p L) _ (fun j hj h => inside ⟨j,hj,h⟩)).mp hx
    exact ((max_nonneg arcs).trans_lt hh).ne' ((finite_range p L _).mp old).2

variable (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
  (i j : Fin g) (hi : i ∉ l) (hj : j ∉ l) (hne : j ≠ i)
  (s : Cutoff (arcs i)) (t : Cutoff (arcs j))

local notation "ci" => next p L arcs o v l hl i hi
local notation "cj" => next p L arcs o v l hl j hj
private abbrev U := ↥(Coordinates.outside ci (arcs i) s.radius)

private def oldPoint (y : StandardSphere 4) (ho : y ∉ range (stage p L arcs l))
    (hu : y ∉ (ci).closedBlock s.radius) : U p L arcs l hl o v i hi s :=
  ⟨⟨y,fun hm => ho (((ci).ranges_agree_outside _ _ s.large s.bounded hu).mp hm)⟩,hu⟩

private theorem above_block (x : Space) (h : ℝ) (hh : s.radius < h) :
    liftAt p L x h ∉ (ci).closedBlock s.radius := by
  rintro ⟨b,hb,eqn⟩
  have e := coordHeight p L i b x h eqn
  have hd := hb.2
  rw [Metric.mem_closedBall,dist_zero_right] at hd
  exact (not_le.mpr hh) (e ▸ ((Complex.re_le_norm _).trans ((le_max_right _ _).trans hd)))

private theorem up_clear (q : Fin g) (hq : q ∉ l) (h : ℝ) (hh : 0<h) :
    block q p L (1,0,(h:ℂ)) ∉ range (stage p L arcs l) := fun hm =>
  hh.ne' (Complex.ofReal_eq_zero.mp ((untouched p L arcs l q hq _).mp hm))

private def upperPlane (h : ℝ) (hh : maxRadius arcs < h) (hR : s.radius < h) :
    C(Space,U p L arcs l hl o v i hi s) := by
  refine ⟨fun x => oldPoint p L arcs l hl o v i hi s _ (above_stage p L arcs l hl x h hh)
    (above_block p L arcs l hl o v i hi s x h hR),?_⟩
  apply Continuous.subtype_mk; apply Continuous.subtype_mk
  exact (Rim.puncture p L).symm.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => by simp)

private theorem up_off (h : ℝ) (hh : s.radius<h) : block i p L (1,0,(h:ℂ)) ∉ (ci).closedBlock s.radius := by
  change (ci).block _ ∉ _
  rw [(ci).mem_closedBlock_iff,not_le]
  exact hh.trans_le ((le_abs_self h).trans (by simp [Prod.norm_def,Real.norm_eq_abs]))
include hne in
private theorem other_off (h : ℝ) : block j p L (1,0,(h:ℂ)) ∉ (ci).closedBlock s.radius := fun hm =>
  Set.disjoint_left.mp (disjoint_targets j p L hne)
    ((block j p L).map_source (block_full j p L ▸ mem_univ _)) ((ci).closedBlock_subset_target _ hm)

private def topHeight := maxRadius arcs + s.d + t.d + 1
private theorem top_a : s.d ≤ topHeight arcs i j s t := by
  dsimp [topHeight]; linarith [max_nonneg arcs,t.hd]
private theorem top_b : t.d ≤ topHeight arcs i j s t := by
  dsimp [topHeight]; linarith [max_nonneg arcs,s.hd]
private theorem top_high : maxRadius arcs < topHeight arcs i j s t := by
  dsimp [topHeight]; linarith [s.hd,t.hd]

/-- A ray segment above an untouched disk, with the old image and the closed
active cutoff removed throughout. -/
private def along (q : Fin g) (hq : q ∉ l) (d H : ℝ) (hd : 0<d) (hH : d≤H)
    (hcut : ∀ r, d≤r → block q p L (1,0,(r:ℂ)) ∉ (ci).closedBlock s.radius) :
    C(unitInterval,U p L arcs l hl o v i hi s) := by
  let r := fun t : unitInterval => d+t.val*(H-d)
  have hr (t : unitInterval) : d ≤ r t := le_add_of_nonneg_right (mul_nonneg t.property.1 (sub_nonneg.mpr hH))
  refine ⟨fun t => oldPoint p L arcs l hl o v i hi s _ (up_clear p L arcs l q hq _ (hd.trans_le (hr t))) (hcut _ (hr t)),?_⟩
  apply Continuous.subtype_mk; apply Continuous.subtype_mk
  have hB : Continuous (block q p L) := continuousOn_univ.mp (block_full q p L ▸ (block q p L).contMDiffOn_toFun.continuousOn)
  exact hB.comp (continuous_const.prodMk (continuous_const.prodMk (Complex.continuous_ofReal.comp
    (continuous_const.add (continuous_subtype_val.mul continuous_const)))))

local instance : PathConnectedSpace ((ci).outside (arcs i) s.radius) := Cutoff.outsideConnected _ _
local instance : PathConnectedSpace (Cutoff.SliceExterior (arcs i)) := (arcs i).complement_pathConnected

/-- A piecewise linear route in the stereographic affine coordinates. Rise
above the first disk to a common height, cross over the whole compact
replacement region, then descend vertically over the unused disk. -/
def affineConnector : Path (s.star ci).center
    (outsideCircle ci cj s t (disjoint_targets j p L hne) 1) := by
  let H := topHeight arcs i j s t
  let P := upperPlane p L arcs l hl o v i hi s H (top_high arcs i j s t)
    (s.hr.trans_le (top_a arcs i j s t))
  let u := along p L arcs l hl o v i hi s i hi s.d H s.hd (top_a arcs i j s t)
    (fun r hr => up_off p L arcs l hl o v i hi s r (s.hr.trans_le hr))
  let w := along p L arcs l hl o v i hi s j hj t.d H t.hd (top_b arcs i j s t)
    (fun r _ => other_off p L arcs l hl o v i j hi hne s r)
  let A := (Cycles.diskCycle i 1).val
  let B := (Cycles.diskCycle j 1).val
  have ui : Path (s.star ci).center (P A) := by
    refine ⟨u,?_,?_⟩
    · apply Subtype.ext; apply Subtype.ext
      change block i p L (1,0,((s.d+(0:unitInterval).val*(H-s.d):ℝ):ℂ)) =
        block i p L (1,0,s.d • ((1:Circle):ℂ))
      simp [Complex.real_smul]
    · apply Subtype.ext; apply Subtype.ext
      change block i p L (1,0,((s.d+(1:unitInterval).val*(H-s.d):ℝ):ℂ)) = liftAt p L A H
      simp only [Set.Icc.coe_one,one_mul]
      rw [show s.d + (H - s.d) = H by ring]
      exact block_real i p L 1 H
  have wj : Path (outsideCircle ci cj s t (disjoint_targets j p L hne) 1) (P B) := by
    refine ⟨w,?_,?_⟩
    · apply Subtype.ext; apply Subtype.ext
      change block j p L (1,0,((t.d+(0:unitInterval).val*(H-t.d):ℝ):ℂ)) =
        block j p L (1,0,t.d • ((1:Circle):ℂ))
      simp [Complex.real_smul]
    · apply Subtype.ext; apply Subtype.ext
      change block j p L (1,0,((t.d+(1:unitInterval).val*(H-t.d):ℝ):ℂ)) = liftAt p L B H
      simp only [Set.Icc.coe_one,one_mul]
      rw [show t.d + (H - t.d) = H by ring]
      exact block_real j p L 1 H
  exact ui.trans (((Path.segment A B).map P.continuous).trans wj.symm)

end EmbeddedSurfaces.Geometry.Seed.DiskTransport

#print axioms EmbeddedSurfaces.Geometry.Seed.DiskTransport.above_stage
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskTransport.affineConnector
