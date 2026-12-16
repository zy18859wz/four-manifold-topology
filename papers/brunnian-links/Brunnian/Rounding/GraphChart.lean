module

public import Brunnian.Rounding.Track
public import Brunnian.Rounding.Regular

/-!
# Smooth charts on the bent subgraph

The angle is retained and the new squared radius is 1 + u.
The third coordinate now measures depth below the graph.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing.Bend.Graph

open Set Function Filter Topology Branched Partner Relative.Fibers Relative.Tube
open scoped ContDiff

variable {s d D : ℝ} {z : V}

def domain (s : ℝ) : Region := {x | 0 < fstSq x ∧ 0 < 1 + acrossGap s x}

theorem domain_open (s : ℝ) : IsOpen (domain s) :=
  (isOpen_lt continuous_const first_sm.continuous).inter
    (isOpen_lt continuous_const (continuous_const.add (across_sm s).continuous))

theorem in_domain (hD : D < 1) (hz : z ∈ box s D) : z ∈ domain s :=
  ⟨box_pos hD hz,by linarith [(abs_le.mp hz.2.1).1]⟩

variable (q : Graph d)

def patch (s : ℝ) (x : V) :=
  polar (1 + acrossGap s x) (q.f (acrossGap s x) - alongGap s x) (angle x)

def unpatch (s : ℝ) (y : V) :=
  place s (fstSq y - 1) (q.f (fstSq y - 1) - y 2) (angle y)

theorem patch_sq (hz : z ∈ domain s) : fstSq (q.patch s z) = 1 + acrossGap s z :=
  polar_sq hz.2 (angle_circle hz.1) _

theorem patch_height (s : ℝ) (z : V) :
    q.patch s z 2 = q.f (acrossGap s z) - alongGap s z := rfl

theorem unpatch_eq (hz : z ∈ domain s) :
    q.unpatch s (q.patch s z) = place s (acrossGap s z) (alongGap s z) (angle z) := by
  have e : angle (q.patch s z) = angle z := angle_polar hz.2 (angle_circle hz.1) _
  rw [unpatch,q.patch_sq hz,add_sub_cancel_left,q.patch_height,sub_sub_cancel,e]

theorem patch_emb (hs : s^2 = 1) : IsEmb (q.patch s) (plane 3 ∩ domain s) (plane 3) := by
  have a := across_sm s
  have b := along_sm s
  have t := q.smooth
  refine ⟨fun _ _ => polar_plane _ _ _,polar_smooth (.of_contDiff (by fun_prop))
    (.of_contDiff (by fun_prop)) (fun _ h => h.2.2) (fun _ h => h.2.1),q.unpatch s,?_,?_⟩
  · intro z hz
    rw [q.unpatch_eq hz.2,place_here hs hz.2.1 hz.1]
  · have r := first_sm
    unfold unpatch place
    apply polar_smooth
    · exact .of_contDiff (by unfold radius; fun_prop)
    · exact .of_contDiff (by unfold axial; fun_prop)
    · rintro _ ⟨x,hx,rfl⟩
      rw [q.patch_sq hx.2,add_sub_cancel_left,q.patch_height,sub_sub_cancel,radius_eq]
      exact hx.2.1
    · rintro _ ⟨x,hx,rfl⟩
      rw [q.patch_sq hx.2]
      exact hx.2.2

def subgraph (s : ℝ) : Region := {x ∈ plane 3 | alongGap s x ≤ q.f (acrossGap s x)}
def level (s : ℝ) : Region := {x ∈ plane 3 | alongGap s x = q.f (acrossGap s x)}

theorem regular (hs : s^2 = 1) (hD : D < 1) (hz : z ∈ box s D) (p : z ∈ q.subgraph s) :
    Regular (q.subgraph s) (q.level s) z := by
  have b := q.patch_emb hs
  obtain ⟨W,hw,e⟩ := plane_open b (domain_open _)
  have g := near_chart (domain_open _) hw (b.on_image Subset.rfl e)
    (show z ∈ plane 3 ∩ domain s from ⟨hz.1,in_domain hD hz⟩)
  refine chart_regular g (fun _ h => h.1) p ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (and_iff_right hx).trans sub_nonneg.symm
  · exact (and_iff_right p.1).trans (eq_comm.trans sub_eq_zero.symm)

end Brunnian.Bing.Bend.Graph
