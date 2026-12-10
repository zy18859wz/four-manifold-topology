import EmbeddedSurfaces.Geometry.SeedDiskWhiskers
import EmbeddedSurfaces.Geometry.SeedDiskTransport
import EmbeddedSurfaces.Geometry.SeedDiskAssembly

/-! A single common outside space for the whole preliminary disk history.
It contains the roof, all the fixed basing paths and every attaching normal
circle, before, during and after the disjoint replacements. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.CommonRoof
open DiskChart DiskHistory DiskTransport Rim RimIncidence OAI.AlgebraicTopology.VanKampen
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (arcs : Fin g → LongArc) (s : ∀ i, Cutoff (arcs i))
private abbrev B (i : Fin g) := block i p L
private def excluded (i : Fin g) : Set (StandardSphere 4) :=
  B p L i '' (univ ×ˢ Metric.closedBall (0:Slice) (s i).radius)

def common : Set (StandardSphere 4) := {x |
  (∀ (l : List (Fin g)), l.Nodup → x ∉ range (stage p L arcs l)) ∧
  ∀ i, x ∉ excluded p L arcs s i}
local notation "U" => common p L arcs s
local notation "H" => DiskWhiskers.height arcs s

def intoStage (l : List (Fin g)) (hl : l.Nodup) : C(U, OpenComplement (stage p L arcs l)) :=
  ⟨fun x => ⟨x.val,x.property.1 l hl⟩,continuous_subtype_val.subtype_mk _⟩

private theorem closed_slope (i : Fin g) (a : Block) :
    B p L i a ∈ excluded p L arcs s i ↔ ‖a.2‖ ≤ (s i).radius := by
  constructor
  · rintro ⟨a',ha,e⟩
    obtain rfl := (B p L i).toPartialEquiv.injOn (block_full i p L ▸ mem_univ _) (block_full i p L ▸ mem_univ _) e
    simpa [Metric.mem_closedBall] using ha.2
  · intro h; exact ⟨a,⟨mem_univ _,by simpa [Metric.mem_closedBall] using h⟩,rfl⟩

private theorem off_other (i j : Fin g) (h : i ≠ j) (a : Block) : B p L i a ∉ excluded p L arcs s j := by
  rintro ⟨b,_,e⟩
  exact Set.disjoint_left.mp (disjoint_targets i p L h) ((B p L i).map_source (block_full i p L ▸ mem_univ _))
    (e ▸ (B p L j).map_source (block_full j p L ▸ mem_univ _))

theorem shell_safe (i : Fin g) (a : Block) (ha : a.2.2 ≠ 0) (hb : (s i).radius < ‖a.2‖) :
    B p L i a ∈ U := by
  refine ⟨fun l hl => ?_,fun j => ?_⟩
  · by_cases mem : i ∈ l
    · exact fun h => ((arcs i).off_axis_iff (s i).large (s i).bounded hb).mpr ha
        ((processed p L arcs hl mem a).mp h)
    · exact fun h => ha ((untouched p L arcs l i mem a).mp h)
  · by_cases e : i=j
    · subst j; exact fun h => hb.not_ge ((closed_slope p L arcs s i a).mp h)
    · exact off_other p L arcs s i j e a

private theorem high : maxRadius arcs < H := by
  have hd := Finset.sum_nonneg (s:=Finset.univ) (f:=fun i => (s i).d) (fun i _ => (s i).hd.le)
  unfold DiskWhiskers.height; linarith

private theorem above (i : Fin g) : (s i).d ≤ H := by
  have hr : 0 ≤ maxRadius arcs := Finset.sum_nonneg (fun j _ => zero_le_one.trans (Cutoff.exists_for (arcs j)).some.large)
  have hd := Finset.single_le_sum (f:=fun i => (s i).d) (fun i _ => (s i).hd.le) (Finset.mem_univ i)
  unfold DiskWhiskers.height; linarith

private theorem roof_safe (x : Space) : liftAt p L x H ∈ U := by
  refine ⟨fun l hl => above_stage p L arcs l hl x H (high arcs s),?_⟩
  rintro i ⟨a,ha,e⟩
  have he : a.2.2.re = H := congrArg Prod.snd ((Rim.puncture p L).symm.injOn (by simp) (by simp) e)
  have hR : ‖a.2‖ ≤ (s i).radius := by simpa [Metric.mem_closedBall] using ha.2
  exact ((s i).hr.trans_le (above arcs s i)).not_ge (he ▸ (Complex.re_le_norm _).trans ((le_max_right _ _).trans hR))

def base : U := ⟨liftAt p L 0 H,roof_safe p L arcs s 0⟩
def circle (i : Fin g) : C(Circle,U) := by
  refine ⟨fun z => ⟨B p L i (1,0,(s i).d • (z:ℂ)),shell_safe p L arcs s i _
    (smul_ne_zero (s i).hd.ne' z.coe_ne_zero) ?_⟩,?_⟩
  · exact (s i).hr.trans_le (by simp [Prod.norm_def,Real.norm_eq_abs,abs_of_pos (s i).hd])
  · apply Continuous.subtype_mk
    apply (continuousOn_univ.mp (block_full i p L ▸ (B p L i).contMDiffOn_toFun.continuousOn)).comp
    fun_prop

private theorem route_safe (i : Fin g) (t : unitInterval) :
    (((DiskWhiskers.whiskers p L arcs s i).evalAt (1,0)) t).val ∈ U := by
  rw [DiskWhiskers.whisker_trace]
  unfold DiskWhiskers.route
  split_ifs with h
  · exact roof_safe p L arcs s _
  · let r := (s i).d + (1 - (2*t.val-1))*(H-(s i).d)
    have hd : (s i).d ≤ r := le_add_of_nonneg_right
      (mul_nonneg (by linarith [t.property.2]) (sub_nonneg.mpr (above arcs s i)))
    rw [central_curve]
    change (Rim.puncture p L).symm (((Cycles.diskCycle i) 1).val,r) ∈ U
    rw [← block_real]
    exact shell_safe p L arcs s i _ (Complex.ofReal_ne_zero.mpr ((s i).hd.trans_le hd).ne')
      ((s i).hr.trans_le (hd.trans ((le_abs_self _).trans (by simp [Prod.norm_def,Real.norm_eq_abs]))))

def whisker (i : Fin g) : Path (base p L arcs s) (circle p L arcs s i 1) where
  toFun t := ⟨_,route_safe p L arcs s i t⟩
  continuous_toFun := (continuous_subtype_val.comp ((DiskWhiskers.whiskers p L arcs s i).evalAt (1,0)).continuous).subtype_mk _
  source' := Subtype.ext (congrArg (Subtype.val : DiskWhiskers.Exterior p L arcs → _) (((DiskWhiskers.whiskers p L arcs s i).evalAt (1,0)).source))
  target' := Subtype.ext (congrArg (Subtype.val : DiskWhiskers.Exterior p L arcs → _) (((DiskWhiskers.whiskers p L arcs s i).evalAt (1,0)).target))

def mu (i : Fin g) := Rim.DisjointMeridian.atStart (whisker p L arcs s i) (meridian (circle p L arcs s i) 1)

variable (l : List (Fin g)) (hl : l.Nodup)
def slice (i : Fin g) (hi : i ∈ l) : C(Cutoff.SliceExterior (arcs i),OpenComplement (stage p L arcs l)) := by
  refine ⟨fun x => ⟨B p L i (1,x.val),fun hm => x.property ((processed p L arcs hl hi _).mp hm)⟩,?_⟩
  apply Continuous.subtype_mk
  exact (continuousOn_univ.mp (block_full i p L ▸ (B p L i).contMDiffOn_toFun.continuousOn)).comp
    (continuous_const.prodMk continuous_subtype_val)

def factor (i : Fin g) (hi : i ∈ l) :
    DiskAssembly.knotGroup arcs s i →* Loops _ (intoStage p L arcs s l hl (base p L arcs s)) :=
  mapBasedLoops (slice p L arcs l hl i hi) (.mk ((whisker p L arcs s i).map (intoStage p L arcs s l hl).continuous))

variable (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4)) (i : Fin g) (hi : i ∉ l)
local notation "C₀" => next p L arcs o v l hl i hi
local notation "outsideNow" => Coordinates.outside C₀ (arcs i) (Cutoff.radius (s i))

/-- The identity on underlying points into the active van Kampen outside. -/
def outside : C(U,↥outsideNow) := by
  refine ⟨fun x => ⟨⟨x.val,fun h => x.property.1 l hl (((C₀).ranges_agree_outside _ _ (s i).large
    (s i).bounded (x.property.2 i)).mp h)⟩,x.property.2 i⟩,?_⟩
  exact (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Earlier knot groups in their entirety lie in the next common outside. -/
def previous (j : Fin g) (hj : j ∈ l) : C(Cutoff.SliceExterior (arcs j),↥outsideNow) := by
  have hji : j ≠ i := fun e => hi (e ▸ hj)
  have off (x : Cutoff.SliceExterior (arcs j)) : B p L j (1,x.val) ∉ (C₀).closedBlock (s i).radius :=
    off_other p L arcs s j i hji _
  refine ⟨fun x => ⟨⟨(slice p L arcs l hl j hj x).val,fun h => (slice p L arcs l hl j hj x).property
    (((C₀).ranges_agree_outside _ _ (s i).large (s i).bounded (off x)).mp h)⟩,off x⟩,?_⟩
  exact ((continuous_subtype_val.comp (slice p L arcs l hl j hj).continuous).subtype_mk _).subtype_mk _

end EmbeddedSurfaces.Geometry.Seed.CommonRoof

#print axioms EmbeddedSurfaces.Geometry.Seed.CommonRoof.whisker
#print axioms EmbeddedSurfaces.Geometry.Seed.CommonRoof.outside
#print axioms EmbeddedSurfaces.Geometry.Seed.CommonRoof.previous

#print axioms EmbeddedSurfaces.Geometry.Seed.CommonRoof.shell_safe
