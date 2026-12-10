import EmbeddedSurfaces.Geometry.RimVerticalMeridianSeedTail
import EmbeddedSurfaces.Geometry.SeedSurfaceFactorCalibration
import EmbeddedSurfaces.Geometry.SeedDiffeomorphicNormalTube

/-! The positive normal fiber of the preliminary tube is the signed common
roof meridian when evaluated by any abelian character. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 750000
namespace EmbeddedSurfaces.Geometry.Seed.VerticalTail
open Rim RimIncidence Rim.VerticalMeridian Cutoff RoofStep DisjointMeridian DiskChart DiskHistory
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (arcs : Fin g → LongArc) (s : ∀ i, Cutoff (arcs i)) (i : Fin g)
    (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
local notation "base" => CommonRoof.base p L arcs s
local notation "P₀" => CommonRoof.intoStage p L arcs s [] List.nodup_nil
local notation "P₁" => CommonRoof.intoStage p L arcs s (List.finRange g) (List.nodup_finRange g)
local notation "x" => foot p L arcs s i
local notation "U" => CommonRoof.common p L arcs s
local notation "μ" => SurfaceFactor.signedMeridian p L arcs s i

private theorem mapped {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Circle,Y)) (j : C(Y,Z)) {u : Y} (b : Path u (f 1)) :
    onLoops j u (atStart b (meridian f 1)) =
      rebase (b.map j.continuous) (meridian (j.comp f) 1) := by
  rw [atStart_map]
  exact congrArg (atStart _) (onLoops_comp f j 1 ((winding 1).symm (.ofAdd 1))).symm

private theorem disk_circle : (P₀).comp (CommonRoof.circle p L arcs s i) =
    (Complement.toRound g p L).comp (DiskMeridian.affine i (s i).d (s i).hd) := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change block i p L (1,0,(s i).d • (z:ℂ)) = (Rim.puncture p L).symm ((DiskMeridian.affine i (s i).d (s i).hd z).val)
  rw [block_formula,DiskMeridian.affine_formula]; rfl

include o v in
private theorem common_fiber (m : C(Circle,U)) (b : Path base (m 1))
    (round : ((P₀).comp m).Homotopic ((Tube.framed g p L).boundary.comp (Boundary.fiber x))) :
    rebase (b.map (P₁).continuous) (meridian ((P₁).comp m) 1) = μ := by
  let a := CommonRoof.whisker p L arcs s i
  have eqn : onLoops P₀ base (atStart b (meridian m 1)) = onLoops P₀ base (CommonRoof.mu p L arcs s i) :=
    (mapped m P₀ b).trans ((round_paths i (s i).hd x p L _ _ (disk_circle p L arcs s i)
      round (a.map (P₀).continuous) (b.map (P₀).continuous)).trans
        (mapped (CommonRoof.circle p L arcs s i) P₀ a).symm)
  exact (mapped m P₁ b).symm.trans (BasedDiskGroup.round_relation p L arcs s o v _ _ i _ _ eqn)

attribute [local irreducible] DiskChart.block Tube.framed foot

variable (T : ∀ i, FramedTube (s i)) (K : ProductTube (preliminary p L arcs)) (u : C(surface g,Circle))
variable (q : surface g) {r : ℝ} (hr : 0<r)
    (rad : ∀ y z, K.chart (y,z) = NormalGerm.germ p L arcs s T (y,OpenPartialHomeomorph.univBall (0:ℂ) r z))


include o v hr rad in
/-- The sign is unchanged by uniform smooth radial compression, the
rotation that normalizes the horizontal push-off, and arbitrary basing. -/
theorem initial_character {B : Type*} [CommGroup B]
    (χ : Loops (DiskWhiskers.Exterior p L arcs) (DiskWhiskers.base p L arcs s) →* B)
    (path : Path (DiskWhiskers.base p L arcs s) (((K.reframe u).unitSection (ContinuousMap.const _ 1)) q)) :
    χ (rebase path (Boundary.meridian (K.reframe u).boundary q)) = χ μ := by
  obtain ⟨ε,hε,near⟩ := tail_radius p L arcs s i
  obtain ⟨a,b,ha,hb,small,comp⟩ := compression hr hε
  let m := fiber p L arcs s i ε near b hb small
  let σ := whisker p L arcs s i ε near b hb small
  have round : ((P₀).comp m).Homotopic ((Tube.framed g p L).boundary.comp (Boundary.fiber x)) :=
    ⟨tubeScale (Tube.framed g p L) x b hb⟩
  have element := common_fiber p L arcs s i o v m σ round
  have same : (P₁).comp m = smallCircle K x a ha := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change (Tube.framed g p L).chart (x,b • (z:ℂ))=K.chart (x,a • (z:ℂ))
    obtain ⟨box,far,eqn⟩ := near (b • (z:ℂ)) (by simpa [norm_smul,abs_of_pos hb] using small)
    rw [rad,comp,NormalGerm.germ_at_straight_end p L arcs s T i x _ box far eqn]
  let l := PathConnectedSpace.somePath x q
  let H : (K.boundary.comp (Boundary.fiber x)).Homotopy (K.boundary.comp (Boundary.fiber q)) :=
    { toFun := fun z => K.boundary (l z.1,z.2)
      continuous_toFun := K.boundary.continuous.comp ((l.continuous.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun _ => by simp [Boundary.fiber]
      map_one_left := fun _ => by simp [Boundary.fiber] }
  have hom : ((P₁).comp m).Homotopic ((K.reframe u).boundary.comp (Boundary.fiber q)) :=
    same ▸ ⟨((tubeScale K x a ha).trans H).trans (K.reframe_fiber_homotopy u q (PathConnectedSpace.somePath _ _))⟩
  exact (homotopic_value (f:=(P₁).comp m) (g:=(K.reframe u).boundary.comp (Boundary.fiber q)) χ (σ.map (P₁).continuous) path hom).symm.trans (congrArg χ element)

end EmbeddedSurfaces.Geometry.Seed.VerticalTail
#print axioms EmbeddedSurfaces.Geometry.Seed.VerticalTail.initial_character
