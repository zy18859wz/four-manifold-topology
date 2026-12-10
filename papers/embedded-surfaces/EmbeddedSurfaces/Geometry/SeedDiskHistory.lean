import EmbeddedSurfaces.Geometry.SeedRimBlock
import EmbeddedSurfaces.Geometry.RimBareReplacement
import EmbeddedSurfaces.Geometry.RimDiskParallel
import Mathlib.Data.List.FinRange

/-! Realization of the entire meridian-disk part of the seed construction.
The still unprocessed disks admit actual filling planes in the old complement,
at height one. Basing and null slope are recomputed at each step. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Seed.DiskHistory
open Rim DiskChart OAI.AlgebraicTopology.VanKampen

variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four) (arcs : Fin g → LongArc)
private abbrev blocks : Fin g → Bare.BlockChart (StandardSphere 4) := fun j => block j p L

def stage (l : List (Fin g)) : surface g → StandardSphere 4 :=
  Bare.iterate (blocks p L) arcs (roundMap p L g) l

private theorem disj {l : List (Fin g)} (h : l.Nodup) :
    l.Pairwise fun i j => Disjoint ((blocks p L) i).target ((blocks p L) j).target :=
  h.imp (fun hij => disjoint_targets _ p L hij)

theorem smooth_stage (l : List (Fin g)) (h : l.Nodup) :
    IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (stage p L arcs l) :=
  Bare.iterate_embedding _ _ _ l (round_embedding p L g) (fun j _ => block_full j p L)
    (fun j _ => block_meets j p L) (disj p L h)

theorem processed {l : List (Fin g)} (h : l.Nodup) {i : Fin g} (hi : i ∈ l) (b : Block) :
    block i p L b ∈ range (stage p L arcs l) ↔ b.2 ∈ range (arcs i).arc :=
  Bare.iterate_inside _ _ _ l (round_embedding p L g) (fun j _ => block_full j p L)
    (fun j _ => block_meets j p L) (disj p L h) i hi b

theorem untouched (l : List (Fin g)) (i : Fin g) (hi : i ∉ l) (b : Block) :
    block i p L b ∈ range (stage p L arcs l) ↔ b.2.2 = 0 := by
  apply (Bare.iterate_range_outside (blocks p L) arcs _ l (fun j _ => block_full j p L) _ _).trans (block_meets i p L b)
  intro j hj
  exact Set.disjoint_left.mp (disjoint_targets i p L (fun h => hi (h ▸ hj)))
    ((block i p L).map_source (block_full i p L ▸ mem_univ b))

def preliminary := stage p L arcs (List.finRange g)
theorem preliminary_embedding : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (preliminary p L arcs) :=
  smooth_stage p L arcs _ (List.nodup_finRange g)
theorem preliminary_inside (i : Fin g) (b : Block) :
    block i p L b ∈ range (preliminary p L arcs) ↔ b.2 ∈ range (arcs i).arc :=
  processed p L arcs (List.nodup_finRange g) (List.mem_finRange i) b

/-- A complete plane above the unused disk is disjoint even after replacing
all the preceding annuli. -/
def raised (i : Fin g) (w : ℂ) : StandardSphere 4 :=
  (Rim.puncture p L).symm (VerticalDisk.parametrization i (w.re,w.im),1)

private theorem raised_outside {i j : Fin g} (hij : i ≠ j) (w : ℂ) :
    raised p L i w ∉ (block j p L).target := by
  intro hx
  let b := (block j p L).symm (raised p L i w)
  have eqn : block j p L b = raised p L i w := (block j p L).right_inv hx
  have same := (Rim.puncture p L).symm.injOn (by simp) (by simp) eqn
  have hx := congrArg (fun y : Puncture.Four => y.1.1) same
  change center j + Polar.beta (band j) b.2.1 = center i at hx
  have hh := Polar.beta_mem (band_pos j) b.2.1
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hh
  rcases abs_lt.mp (hh.trans (band_lt j)) with ⟨lb,ub⟩
  rcases lt_or_gt_of_ne hij with h|h
  · have he : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    unfold center at hx; linarith
  · have he : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
    unfold center at hx; linarith

def filling (l : List (Fin g)) (i : Fin g) (hi : i ∉ l) : C(ℂ,OpenComplement (stage p L arcs l)) := by
  refine ⟨fun w => ⟨raised p L i w,?_⟩,?_⟩
  · have e := Bare.iterate_range_outside (blocks p L) arcs (roundMap p L g) l
      (fun j _ => block_full j p L) (raised p L i w)
      (fun j hj => raised_outside p L (i := i) (j := j) (fun eqn => hi (eqn ▸ hj)) w)
    intro h
    have bad := ((finite_range (g := g) p L (VerticalDisk.parametrization i (w.re,w.im),1)).1 (e.mp h)).2
    exact one_ne_zero bad
  · apply Continuous.subtype_mk
    apply (Rim.puncture p L).symm.continuousOn.comp_continuous _ (fun _ => by simp)
    change Continuous (fun w : ℂ => (VerticalDisk.parametrization i (w.re,w.im),(1:ℝ)))
    unfold VerticalDisk.parametrization VerticalDisk.factor VerticalDisk.ordinate hole
    fun_prop

variable (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))
def oriented (l : List (Fin g)) (h : l.Nodup) : SurfaceIn (roundSphere 4 (by decide) v) where
  surface := orientedSurface g o
  parametrization := stage p L arcs l
  embedded := smooth_stage p L arcs l h

def next (l : List (Fin g)) (h : l.Nodup) (i : Fin g) (hi : i ∉ l) :
    Coordinates (oriented p L arcs o v l h) :=
  Coordinates.ofBlock _ _ (block_full i p L) (untouched p L arcs l i hi)

theorem next_map (l : List (Fin g)) (h : l.Nodup) (i : Fin g) (hi : i ∉ l) :
    (next p L arcs o v l h i hi).replaceMap (arcs i) = stage p L arcs (l ++ [i]) := by
  rw [← Bare.oriented_agreement]
  unfold stage Bare.iterate; rw [List.foldl_append]; rfl

theorem slope (l : List (Fin g)) (h : l.Nodup) (i : Fin g) (hi : i ∉ l) (s : Cutoff (arcs i)) :
    Cutoff.oldSlope (next p L arcs o v l h i hi) s = 1 := by
  apply Cutoff.oldSlope_of_filling _ _ (⟨fun z : Circle => (z:ℂ),continuous_subtype_val⟩ : C(Circle,ℂ))
    (filling p L arcs l i hi) (⟨1,show (0:ℝ)<1 from zero_lt_one⟩ : Set.Ioi (0:ℝ))
  intro z
  apply Subtype.ext
  exact block_real i p L z 1

/-- The geometric recursion at every fresh entry has just one common
meridian. Its left-hand group is the complement of the updated embedding. -/
def group_step (l : List (Fin g)) (h : l.Nodup) (i : Fin g) (hi : i ∉ l) (s : Cutoff (arcs i)) :=
  Cutoff.diskGroup (next p L arcs o v l h i hi) s (slope p L arcs o v l h i hi s)
end EmbeddedSurfaces.Geometry.Seed.DiskHistory
