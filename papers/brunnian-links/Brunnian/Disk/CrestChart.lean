module

public import Brunnian.Disk.FaceCharts

/-!
# Smooth charts along the rounded corner

Use squared radii 1−v+h(u), 1+u, where h is the smoothed absolute
value. Near the new corner these are positive, and the sole constraint
on the first is the ordinary closed disk inequality.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube.Bend

open Set Function Fibers
open scoped ContDiff

variable {R : ℝ} {z : V} (q : Bend R)

def chi (z : V) := 1 - sumGap R z + q.up (diffGap R z)
def psi (R : ℝ) (z : V) := 1 + diffGap R z
def chart (z : V) := radii (q.chi z) (psi R z) z
def patch : Region := {z : V | 0 < fstSq z} ∩ {z : V | fstSq z < 1} ∩
  {z : V | 0 < sndSq z} ∩ {z : V | 0 < q.chi z} ∩ {z : V | 0 < psi R z}

def gapIn (z : V) := 1 - fstSq z + q.up (sndSq z - 1)
def inFirst (z : V) := fstRadius R (sndSq z - 1) (q.gapIn z)
def inSecond (z : V) := sndRadius (sndSq z - 1) (q.gapIn z)
def unchart (z : V) := radii (q.inFirst z) (q.inSecond z) z

theorem chi_sm : ContDiff ℝ ∞ q.chi :=
  (contDiff_const.sub (sum_sm _)).add (q.up_smooth.comp (diff_sm _))

theorem psi_sm (R : ℝ) : ContDiff ℝ ∞ (psi R) := contDiff_const.add (diff_sm R)

theorem gap_sm : ContDiff ℝ ∞ q.gapIn :=
  (contDiff_const.sub first_sm).add (q.up_smooth.comp (second_sm.sub contDiff_const))

theorem inFirst_sm : ContDiff ℝ ∞ q.inFirst :=
  contDiff_const.add ((q.gap_sm.add (second_sm.sub contDiff_const)).div_const _)

theorem inSecond_sm : ContDiff ℝ ∞ q.inSecond :=
  contDiff_const.sub ((q.gap_sm.sub (second_sm.sub contDiff_const)).div_const _)

theorem patch_open : IsOpen q.patch :=
  ((((isOpen_lt continuous_const first_sm.continuous).inter
    (isOpen_lt first_sm.continuous continuous_const)).inter
    (isOpen_lt continuous_const second_sm.continuous)).inter
    (isOpen_lt continuous_const q.chi_sm.continuous)).inter
    (isOpen_lt continuous_const (psi_sm _).continuous)

theorem patch_mem (h : z ∈ q.crest) : z ∈ q.patch := by
  have a := h.1.1
  have b : sumGap R z < q.c :=
    h.2.trans_lt (q.up_small le_rfl q.cut)
  have d : fstSq z < 1 := by linarith [gap_first a,q.small]
  have c : 0 < q.chi z := by
    rw [chi]
    linarith [q.up_pos (diffGap R z),q.cut_lt]
  have f : 0 < psi R z := by
    rw [psi]
    linarith [(abs_le.mp (quadrant_of_sharp a)).1,q.cut_lt]
  exact ⟨⟨⟨⟨q.first_pos a,d⟩,q.base_pos a b.le⟩,c⟩,f⟩

theorem chi_eq (h : z ∈ q.patch) : fstSq (q.chart z) = q.chi z :=
  first_radii _ h.1.2 h.1.1.1.1

theorem psi_eq (h : z ∈ q.patch) : sndSq (q.chart z) = psi R z :=
  second_radii _ h.2 h.1.1.2

theorem back_gap (h : z ∈ q.patch) : q.gapIn (q.chart z) = sumGap R z := by
  rw [gapIn,q.chi_eq h,q.psi_eq h,psi,add_sub_cancel_left,chi]
  ring

theorem back_first (h : z ∈ q.patch) : q.inFirst (q.chart z) = fstSq z := by
  rw [inFirst,q.back_gap h,q.psi_eq h,psi,add_sub_cancel_left,recover_first]

theorem back_second (h : z ∈ q.patch) : q.inSecond (q.chart z) = sndSq z := by
  rw [inSecond,q.back_gap h,q.psi_eq h,psi,add_sub_cancel_left,recover_second]

theorem chart_emb : IsEmb q.chart (plane 4 ∩ q.patch) (plane 4) := by
  have hs : SmoothOn q.chart q.patch :=
    radii_sm (.of_contDiff q.chi_sm) (.of_contDiff (psi_sm R)) (SmoothOn.id _)
      (fun _ h => h.1.2) (fun _ h => h.2) (fun _ h => h.1.1.1.1) (fun _ h => h.1.1.2)
  refine ⟨fun _ _ => radii_plane _ _ _,hs.mono inter_subset_right,q.unchart,?_,?_⟩
  · intro z hz
    rw [unchart,q.back_first hz.2,q.back_second hz.2]
    exact radii_cancel hz.1 hz.2.1.2 hz.2.2 hz.2.1.1.1.1 hz.2.1.1.2
  refine radii_sm (.of_contDiff q.inFirst_sm) (.of_contDiff q.inSecond_sm)
    (SmoothOn.id _) ?_ ?_ ?_ ?_ <;> rintro _ ⟨z,hz,rfl⟩
  · exact (show 0 < fstSq z from hz.2.1.1.1.1).trans_eq (q.back_first hz.2).symm
  · exact (show 0 < sndSq z from hz.2.1.1.2).trans_eq (q.back_second hz.2).symm
  · exact (show 0 < q.chi z from hz.2.1.2).trans_eq (q.chi_eq hz.2).symm
  · exact (show 0 < psi R z from hz.2.2).trans_eq (q.psi_eq hz.2).symm

theorem chart_iff (h : z ∈ plane 4 ∩ q.patch) : z ∈ q.rounded ↔ fstSq (q.chart z) ≤ 1 := by
  rw [q.chi_eq h.2,chi]
  constructor
  · intro hz
    linarith [hz.2]
  intro a
  have e : q.up (diffGap R z) ≤ sumGap R z := by linarith
  obtain ⟨b,c⟩ := (quadrant R z).mp ((q.extensive _).trans e)
  exact ⟨⟨block_iff.mpr ⟨h.1,h.2.1.1.1.2.le,c⟩,b⟩,e⟩

theorem crest_model (h : z ∈ q.crest) : ModeledAt q.rounded (half 4) z :=
  chart_model (A := q.rounded) (fun _ a => a.1.1.1) q.patch_open ⟨h.1,q.patch_mem h⟩
    q.chart_emb (fun _ hz => q.chart_iff hz)

end Brunnian.Relative.Tube.Bend
