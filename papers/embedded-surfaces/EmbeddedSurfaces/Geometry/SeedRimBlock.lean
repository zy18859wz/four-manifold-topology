import EmbeddedSurfaces.Geometry.SeedDiskNeighborhood
import EmbeddedSurfaces.Geometry.RimPolar
import EmbeddedSurfaces.Geometry.RimBlockCoordinates
import EmbeddedSurfaces.Geometry.SeedCycles

/-! Actual smooth rim-surgery blocks on the disk-boundary curves of the
polynomial seed. Both the transverse and normal coordinate widths are
obtained uniformly on a whole circle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace EmbeddedSurfaces.Geometry.Seed.DiskChart
open Rim
variable {g : ℕ} (i : Fin g) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
private abbrev polar := Polar.block (band i) (band_pos i) (band_lt i)
def block : PartialDiffeomorph blockModel (𝓡 4) Block (StandardSphere 4) ∞ :=
  ((polar i).trans (chartHeight i)).trans (roundChart p L)

private theorem inChart (b : Block) : (polar i b).1 ∈ (chart i).source :=
  band_mem i b.1 _ _ (Polar.beta_mem (band_pos i) _) (Polar.beta_mem (band_pos i) _)

theorem block_full : (block i p L).source = univ := by
  apply eq_univ_iff_forall.mpr
  intro b
  exact ⟨⟨mem_univ _,inChart i b,mem_univ _⟩,show _ ∈ (Rim.puncture p L).target by simp⟩

theorem block_formula (b : Block) : block i p L b =
    (Rim.puncture p L).symm (forward i (polar i b).1,(polar i b).2) := rfl

theorem block_real (z : Circle) (r : ℝ) : block i p L (z,0,(r:ℂ)) =
    (Rim.puncture p L).symm ((Cycles.diskCycle i z).val,r) := by
  rw [block_formula,Polar.block_real]
  change (Rim.puncture p L).symm (forward i (Polar.beta (band i) 0,Cycles.vector z),r) = _
  rw [OpenPartialHomeomorph.univBall_apply_zero,at_zero]
  rfl

theorem block_meets (b : Block) : block i p L b ∈ range (roundMap p L g) ↔ b.2.2 = 0 := by
  change roundChart p L ((chart i (polar i b).1),(polar i b).2) ∈ _ ↔ _
  rw [finite_range,surface_iff i (inChart i b)]
  let a := Polar.radius (band i) b.2.2
  have ha : 0 < a := Polar.radius_pos (band_pos i) (band_lt i) _
  have row : ((polar i b).1.2.1)^2 + ((polar i b).1.2.2)^2 = a^2 := by
    change (a*(b.1:ℂ).re)^2+(a*(b.1:ℂ).im)^2=a^2
    rw [mul_pow,mul_pow,← mul_add,show (b.1:ℂ).re^2 + (b.1:ℂ).im^2 = 1 from Cycles.vector_sq b.1,mul_one]
  rw [row]
  constructor
  · rintro ⟨hr,hh⟩
    have heq : a = 1 := by nlinarith
    have ht : Polar.beta (band i) (-b.2.2.im) = 0 := by change 1+_ = 1 at heq; linarith
    have him : -b.2.2.im = 0 := (Polar.beta (band i)).injOn (by simp [Polar.beta]) (by simp [Polar.beta])
      (ht.trans (OpenPartialHomeomorph.univBall_apply_zero _ _).symm)
    exact Complex.ext hh (neg_eq_zero.mp him)
  · intro hz
    change (1+Polar.beta (band i) (-b.2.2.im))^2 = 1 ∧ b.2.2.re = 0
    simp [hz,Polar.beta]

/-- The whole annulus on the intrinsic smooth parameter surface, with both
smooth directions, independent of the choice of integral orientations. -/
def diskAnnulus := annulusOfBlock _ (round_embedding p L g) _ (block_full i p L) (block_meets i p L)

theorem central_curve (z : Circle) : (diskAnnulus i p L).symm (z,0) = Cycles.diskCycle i z := by
  apply (round_embedding p L g).isEmbedding.injective
  exact (annulusOfBlock_inverse _ (round_embedding p L g) _ (block_full i p L) (block_meets i p L) (z,0)).trans
    (block_real i p L z 0)

private theorem first_bound (b : Block) : |(forward i (polar i b).1).1 - center i| < 1 := by
  change |center i + Polar.beta (band i) b.2.1-center i| < 1
  rw [add_sub_cancel_left]
  have h := Polar.beta_mem (band_pos i) b.2.1
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at h
  exact h.trans (band_lt i)

theorem disjoint_targets {j : Fin g} (hne : i ≠ j) : Disjoint (block i p L).target (block j p L).target := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  let a := (block i p L).symm x
  let b := (block j p L).symm x
  have eqn : block i p L a = block j p L b := ((block i p L).right_inv hi).trans ((block j p L).right_inv hj).symm
  rw [block_formula,block_formula] at eqn
  have same := (Rim.puncture p L).symm.injOn (by simp) (by simp) eqn
  have hx := congrArg (fun z : Puncture.Four => z.1.1) same
  have hi' := abs_lt.mp (first_bound i a)
  have hj' := abs_lt.mp (first_bound j b)
  change (forward i _).1 = (forward j _).1 at hx
  rcases lt_or_gt_of_ne hne with h|h
  · have hg : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    unfold center at hi' hj'; linarith
  · have hg : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
    unfold center at hi' hj'; linarith

variable (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4))

def coordinates : Coordinates (embedded g o v p L) :=
  Coordinates.ofBlock _ _ (block_full i p L) (block_meets i p L)

def replacement (k : LongArc) := (coordinates i p L o v).replacement k

private def parallelUp (z : Circle) : Equatorial.upper (Complement.function g) :=
  ⟨⟨((Cycles.diskCycle i z).val,(1:ℝ)),Or.inr one_ne_zero⟩,
    show -|level g (Cycles.diskCycle i z).val| < 1 from (neg_nonpos.mpr (abs_nonneg _)).trans_lt zero_lt_one⟩

private def over : C(Circle,Equatorial.upper (Complement.function g)) :=
  ⟨parallelUp i, (((continuous_subtype_val.comp (Cycles.diskCycle i).continuous).prodMk continuous_const).subtype_mk _).subtype_mk _⟩

set_option maxHeartbeats 800000 in
theorem old_slope {k : LongArc} (s : Cutoff k) : Cutoff.oldSlope (coordinates i p L o v) s = 1 := by
  apply DiskBlock.slope_of_upper _ _ (⟨1,show (0:ℝ) < 1 from zero_lt_one⟩ : Set.Ioi (0:ℝ)) (over i)
  intro z
  apply Subtype.ext
  exact block_real i p L z 1

/-- The one-meridian pushout presentation for actual surgery on the explicit
disk rim. Only the orientations of the two closed manifolds enter the packaging. -/
def surgeryGroup {k : LongArc} (s : Cutoff k) :=
  Cutoff.diskGroup (coordinates i p L o v) s (old_slope i p L o v s)
end EmbeddedSurfaces.Geometry.Seed.DiskChart
