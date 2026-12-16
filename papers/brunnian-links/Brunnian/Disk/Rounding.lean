module

public import Brunnian.Disk.Regularity

/-!
# The local rounding map and its inverse
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube.Bend

open Set Function Fibers
open scoped ContDiff

variable {R : ℝ} {z : V} (q : Bend R)

def round (z : V) := alter R (q.up (sumGap R z)) z
def undo (z : V) := alter R (q.down (sumGap R z)) z

theorem sharp_block (R : ℝ) : sharp R ⊆ block := fun _ h => h.1
theorem rounded_sharp : q.rounded ⊆ sharp R := fun _ h => h.1

theorem round_eq (hz : z ∈ sharp R) (b : q.c ≤ sumGap R z) : q.round z = z := by
  rw [round,(q.forward hz).fixed b,alter_same]

theorem round_smooth : SmoothOn q.round (sharp R) :=
  alter_smooth (SmoothOn.of_contDiff (q.up_smooth.comp (sum_sm R))) (fun _ h => q.forward h)

theorem undo_continuous : ContinuousOn q.undo q.rounded :=
  alter_continuous continuousOn_id (q.down_cont.comp (sum_sm R).continuous).continuousOn
    (fun _ h => q.backward h)

theorem undo_smooth : SmoothOn q.undo (q.rounded \ q.crest) :=
  alter_smooth ((SmoothOn.of_contDiff
    (q.p.inverse.comp ((sum_sm R).pow 2))).sqrt
      (fun _ h => q.p.back_pos (q.square_gt (q.above_minimum h)))) (fun _ h => q.backward h.1)

theorem round_maps : MapsTo q.round (sharp R) q.rounded := by
  intro z hz
  have a := q.forward hz
  refine ⟨a.sharp_mem,?_⟩
  rw [round,a.diff,a.sum]
  have e : diffGap R z ^ 2 ≤ sumGap R z ^ 2 := by
    have m := quadrant_of_sharp hz
    nlinarith only [sq_abs (diffGap R z),mul_self_le_mul_self (abs_nonneg _) m]
  exact Real.sqrt_le_sqrt (q.p.mono.monotone e)

theorem undo_maps : MapsTo q.undo q.rounded (sharp R) :=
  fun _ h => (q.backward h).sharp_mem

theorem left : LeftInvOn q.undo q.round (sharp R) := by
  intro z hz
  rw [undo,round,(q.forward hz).sum,q.cancel_up (gap_nonneg hz)]
  exact (q.forward hz).cancel

theorem right : LeftInvOn q.round q.undo q.rounded := by
  intro z hz
  rw [round,undo,(q.backward hz).sum,q.cancel_down (q.min_gap hz)]
  exact (q.backward hz).cancel

theorem top : TopIso q.round (sharp R) q.rounded :=
  ⟨q.round_maps,q.round_smooth.continuousOn,q.undo,q.undo_maps,q.undo_continuous,q.left,q.right⟩

theorem torus_eq (hz : z ∈ sharp R) : q.round z ∈ q.crest ↔ z ∈ torus R := by
  change q.round z ∈ q.rounded ∧ sumGap R (q.round z) = q.up 0 ↔ _
  rw [and_iff_right (q.round_maps hz),round,(q.forward hz).sum,← gap_zero hz]
  exact ⟨fun e => (gap_nonneg hz).eq_or_lt.elim Eq.symm
    (fun p => ((q.strict_min p).ne e.symm).elim),fun e => by rw [e]⟩

theorem torus_sub (R : ℝ) : torus R ⊆ sharp R := fun _ h => ⟨h.1,h.2.1.ge⟩

theorem image_torus : q.round '' torus R = q.crest := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (q.torus_eq (torus_sub _ hy)).mpr hy
  · intro h
    refine ⟨_,(q.torus_eq (q.undo_maps h.1)).mp ?_,q.right h.1⟩
    rw [q.right h.1]; exact h

theorem compact_crest : IsCompact q.crest := by
  rw [← q.image_torus]
  exact (compact_torus R).image_of_continuousOn (q.round_smooth.continuousOn.mono (torus_sub _))

theorem rounded_off : q.rounded ⊆ sharp R \ torus R := by
  intro z hz
  exact ⟨hz.1,fun a => ((q.up_pos 0).trans_le (q.min_gap hz)).ne' ((gap_zero hz.1).mpr a)⟩

theorem off_diff : IsDiff q.round (sharp R \ torus R) (q.rounded \ q.crest) := by
  have d := q.top.sdiff (torus_sub _) q.image_torus
  exact ⟨⟨d.maps,q.round_smooth.mono sdiff_subset,q.undo,
    fun _ h => q.left h.1,q.undo_smooth.mono d.maps.image_subset⟩,d.onto⟩

theorem above (hz : z ∈ sharp R) (e : R + q.c ≤ fstSq z) : q.c ≤ sumGap R z := by
  linarith [gap_first hz]

end Brunnian.Relative.Tube.Bend
