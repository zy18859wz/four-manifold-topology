module

public import Brunnian.Relative.Axis

/-!
# A null tube separated from every standard half-ball

Work in the open region with second Euclidean coordinate negative.
All the prescribed spanning balls lie on the nonnegative side.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits Stereo
open scoped ContDiff

def pocket (x : V) := pt (x 0/4) ((x 1-2)/4) (x 2/4) (x 3/4) 0

def unpackPocket (x : V) := pt (4*x 0) (4*x 1+2) (4*x 2) (4*x 3) 0

theorem pocket_emb : IsEmb pocket (disk 4) (disk 4) := by
  have hs : ContDiff ℝ ∞ pocket := by
    rw [← contDiffOn_univ]
    apply smooth_pt <;> fun_prop
  have ht : ContDiff ℝ ∞ unpackPocket := by
    rw [← contDiffOn_univ]
    apply smooth_pt <;> fun_prop
  refine ⟨?_, .of_contDiff hs, _, ?_, .of_contDiff ht⟩
  · intro x hx
    refine ⟨pt_plane4 _ _ _ _, ?_⟩
    have h := hx.2
    rw [sq4] at h ⊢
    change (x 0 / 4)^2 + ((x 1-2)/4)^2 + (x 2/4)^2 + (x 3/4)^2 ≤ _
    nlinarith [(abs_le.mp (disk_coord hx 1)).1]
  · intro x hx
    change pt (4*(x 0 / 4)) (4*((x 1-2)/4)+2) (4*(x 2/4)) (4*(x 3/4)) 0 = x
    convert unpack4 hx.1 using 1
    ring_nf

theorem pocket_negative {x : V} (hx : x ∈ disk 4) : ball 1 (pocket x) 1 < 0 := by
  change amp (r (pocket x)) * ((x 1 - 2) / 4) < 0
  exact mul_neg_of_pos_of_neg (amp_pos (r_nonneg _))
    (by linarith [(abs_le.mp (disk_coord hx 1)).2])

theorem span_nonneg {s : ℝ} (hs : |s| < 1) {x : V} (hx : x ∈ halfBall) :
    0 ≤ spanBall s x 1 := by
  change 0 ≤ width s * ht (q x)
  have h : q x ≤ 1 := hx.1.2
  exact mul_nonneg (width_pos hs).le
    (div_nonneg (sub_nonneg.mpr h) (by linarith [q_nonneg x]))

variable {ι : Type}

theorem target {t : ι → ℝ} {B : Four} (P : AxisChoice)
    (hb : B.pts = plus \ omitted t) :
    ∃ v, IsEmb v handle (int4 B.pts) ∧ Represents B v 1 ∧
      ∀ x ∈ v '' handle, x 1 < 0 := by
  obtain ⟨D,hD⟩ := P.disk.model
  have emb : IsEmb (ball 1 ∘ pocket) D.pts B.pts := by
    rw [hD,hb]
    apply (chart_plus.toIsEmb.comp pocket_emb).restrict Subset.rfl
    intro x hx
    refine ⟨chart_plus.maps (pocket_emb.maps hx),?_⟩
    intro hn
    obtain ⟨_, _, _, he⟩ := mem_iUnion.mp hn
    exact (pocket_negative hx).ne he
  let j := Emb.ofMap D B emb
  have o := orient_of_subset P (hb.le.trans (sdiff_subset.trans plus_sub))
  obtain ⟨v,hv,r⟩ := realize_one P.realize (P.dim.orient j o) 1
  have p := r.map j
  rw [map_one] at p
  have hj := j.emb.restrict inside_subset (P.dim.interior j)
  refine ⟨j.f ∘ v,hj.comp hv,p,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact pocket_negative (hD.le (inside_subset (hv.maps hx)))

end Brunnian.Relative

