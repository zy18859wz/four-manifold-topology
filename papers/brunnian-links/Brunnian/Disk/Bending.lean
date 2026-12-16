module

public import Brunnian.Disk.Rounding

/-!
# The rounding homotopy and its effect on the intrinsic interior
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.Tube.Bend

open Set Function Fibers Branched ContinuousMap

variable {R t s : ℝ} {z : V} (q : Bend R)

def interpolate (t s : ℝ) := (1-t)*s + t*q.up s
def flow (t : ℝ) (z : V) := alter R (q.interpolate t (sumGap R z)) z

theorem inter_bounds (ht : t ∈ Times) (s : ℝ) :
    s ≤ q.interpolate t s ∧ q.interpolate t s ≤ q.up s := by
  have a := (le_abs_self s).trans (q.extensive _)
  unfold interpolate
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a ht.1]
  · linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht.2)]

theorem flow_allowed (ht : t ∈ Times) (hz : z ∈ sharp R) :
    q.Allowed z (q.interpolate t (sumGap R z)) := by
  have a := q.inter_bounds ht (sumGap R z)
  refine ⟨hz,?_⟩
  rcases (q.forward hz).2 with e|b
  · exact Or.inl (le_antisymm (a.2.trans_eq e) a.1)
  · exact Or.inr ⟨b.1,a.2.trans_lt b.2.1,(quadrant_of_sharp hz).trans a.1⟩

theorem flow_continuous :
    ContinuousOn (fun x : ℝ × V => q.flow x.1 x.2) (TrackSpace (sharp R)) := by
  have c : Continuous (fun x : ℝ × V => sumGap R x.2) :=
    (sum_sm R).continuous.comp continuous_snd
  have d : Continuous (fun x : ℝ × V => q.interpolate x.1 (sumGap R x.2)) :=
    ((continuous_const.sub continuous_fst).mul c).add
      (continuous_fst.mul (q.up_smooth.continuous.comp c))
  exact alter_continuous continuousOn_snd d.continuousOn (fun _ h => q.flow_allowed h.1 h.2)

theorem flow_closed (ht : t ∈ Times) : MapsTo (q.flow t) q.rounded q.rounded := by
  intro z hz
  have a := q.flow_allowed ht hz.1
  refine ⟨a.sharp_mem,?_⟩
  rw [flow,a.diff,a.sum]
  exact hz.2.trans (q.inter_bounds ht _).1

theorem flow_fix (ht : t ∈ Times) (hz : z ∈ sharp R) (e : R+q.c ≤ fstSq z) :
    q.flow t z = z := by
  rw [flow,(q.flow_allowed ht hz).fixed (q.above hz e),alter_same]

variable {ι : Type} [Finite ι] {L : ι → Region} {u : ι → V → V} (h : DiskTubes L u)
include h

theorem inclusion :
    ∃ e : ↥(installed u q.rounded) ≃ₕ ↥(installed u (sharp R)), ∀ x, (e x).val = x.val := by
  apply install_deformation h (sharp_block _) q.rounded_sharp q.small
    (H := q.flow) (fun _ ht _ hz => q.flow_fix ht hz) q.flow_continuous
  · intro z _
    simp [flow,interpolate,alter_same]
  · have e : q.flow 1 = q.round := by funext z; simp [flow,interpolate,round]
    rw [e]; exact q.round_maps
  · exact fun _ ht _ hz => (q.flow_allowed ht hz).sharp_mem
  · exact fun _ ht => q.flow_closed ht

theorem installed_top : TopIso (act u q.round) (installed u (sharp R)) (installed u q.rounded) :=
  install_top h (sharp_block _) q.rounded_sharp q.small
    (fun _ hz e => q.round_eq hz (q.above hz e)) q.top

theorem installed_off_diff :
    IsDiff (act u q.round) (installed u (sharp R \ torus R)) (installed u (q.rounded \ q.crest)) :=
  install_diff h (sdiff_subset.trans (sharp_block _)) (sdiff_subset.trans q.rounded_off)
    q.small (fun _ hz e => q.round_eq hz.1 (q.above hz.1 e)) q.off_diff

omit [Finite ι] in
theorem installed_image :
    act u q.round '' locus u (torus R) = locus u q.crest := by
  rw [locus,image_iUnion,locus]
  apply iUnion_congr
  intro i
  have k : EqOn (act u q.round ∘ u i) (u i ∘ q.round) (torus R) :=
    fun _ hz => at_tube h i _ hz.1
  rw [← image_comp,image_congr k,image_comp,q.image_torus]

theorem installed_off :
    IsDiff (act u q.round) (installed u (sharp R) \ locus u (torus R))
      (installed u q.rounded \ act u q.round '' locus u (torus R)) := by
  have a := q.installed_off_diff h
  rw [installed_delete h (sharp_block _) (E := torus R) (fun _ g => g.1),
    installed_delete h (q.rounded_sharp.trans (sharp_block _)) (E := q.crest)
      (fun _ g => g.1.1.1)] at a
  rw [q.installed_image h]
  exact a

include q in
theorem sharp_torus_inside :
    int4 (installed u (sharp R \ torus R)) = int4 (installed u (sharp R)) := by
  apply omit_face h (sharp_block _) (E := torus R) (fun _ g => g.1) (compact_torus R)
  intro z hz t ht ht' w
  have a := w.2
  rw [first_stretch,hz.2.1] at a
  exact a.not_gt (mul_lt_of_lt_one_left q.pos (by nlinarith))

theorem rounded_inside :
    int4 (installed u (q.rounded \ q.crest)) = int4 (installed u q.rounded) := by
  apply omit_face h (q.rounded_sharp.trans (sharp_block _)) (E := q.crest)
    (fun _ g => g.1.1.1) q.compact_crest
  intro z hz t ht ht' w
  have a := q.min_gap w
  have b := hz.2
  rw [sumGap,first_stretch,second_stretch,one_pow,one_mul] at a
  rw [sumGap] at b
  linarith only [a,b,mul_lt_of_lt_one_left (q.first_pos hz.1.1) (by nlinarith : t^2 < 1)]

theorem installed_inside :
    IsDiff (act u q.round) (int4 (installed u (sharp R))) (int4 (installed u q.rounded)) := by
  rw [← q.sharp_torus_inside h,← q.rounded_inside h]
  exact (q.installed_off_diff h).on_inside 4

end Brunnian.Relative.Tube.Bend
