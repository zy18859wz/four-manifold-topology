module

public import Brunnian.Background.CompactLoops
public import Brunnian.Background.Disks

/-!
# Thickening a smooth three-ball while excluding a compact set

Work in a connected open neighborhood of the disk in the complement
of the compact set. Inside a small coordinate ball in this neighborhood
choose a model disk. Pull the ball back by supported disk isotopy.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits Stereo
open scoped ContDiff

theorem disk_three_inside :
    IsEmb (fun x : V => (1/2 : ℝ) • x) (disk 3) (int4 (disk 4)) := by
  refine ⟨?_,.of_contDiff (by fun_prop),fun x => (2 : ℝ) • x,?_,.of_contDiff (by fun_prop)⟩
  · intro x hx
    apply inside_disk_iff.mpr
    refine ⟨plane_smul (fun i hi => hx.1 i (by omega)) _,?_⟩
    rw [squareSum_smul,sq4,hx.1 3 (by decide)]
    linarith [show x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1 from (sq3 x) ▸ hx.2]
  · intro x _
    norm_num [smul_smul]

variable {X : Four} {K : Region} {b : V → V}

theorem enclose_three_ball (D : Disks.Parametrized) (o : int4 X.pts = X.pts)
    (hb : IsEmb b (disk 3) X.pts) (ck : IsCompact K) (off : Disjoint K (b '' disk 3)) :
    ∃ a, IsEmb a (disk 4) (int4 X.pts) ∧ b '' disk 3 ⊆ a '' int4 (disk 4) ∧
      Disjoint K (a '' disk 4) := by
  have c := (SphericalCharts.path_disk 3).isConnected.image b hb.smooth.continuousOn
  obtain ⟨U,hu,t,s,e⟩ := X.open_component c
    (fun _ h => ⟨hb.maps.image_subset h,fun g => disjoint_left.mp off g h⟩) ck.isClosed
  obtain ⟨a,ha⟩ := small_ball (X := X.pts) hu
    (by rw [o,inter_comm]; exact t.nonempty)
  rw [inter_comm] at ha
  have h := D (X := X) (k := 3) (by decide) (by decide) (by decide) hu
  rw [show inside 4 X.pts = X.pts from o] at h
  have k := ha.comp (Basis.into_region disk_three_inside)
  obtain ⟨C,_,hc,H,j⟩ := h t (Disks.system_one (hb.restrict Subset.rfl (mapsTo_iff_image_subset.mpr s)))
    (Disks.system_one k)
  have eq := (j ()).resolve_right (fun z => (by decide : (3 : ℕ) ≠ 4) z.1)
  let g := (H.symm sdiff_subset).last
  have dg : IsDiff g X.pts X.pts := (H.symm sdiff_subset).diff sdiff_subset
  have a' : IsEmb a (disk 4) X.pts := ha.restrict Subset.rfl fun _ h => (ha.maps h).1
  refine ⟨g ∘ a,o.symm ▸ dg.toIsEmb.comp a',?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨_,disk_three_inside.maps hx,?_⟩
    change g ((a ∘ _) x) = _
    rw [← show H.last (b x) = (a ∘ _) x from eq hx]
    exact H.left_last sdiff_subset (hb.maps hx)
  · apply disjoint_left.mpr
    rintro _ hy ⟨x,hx,rfl⟩
    have hga : g (a x) ∈ X.pts \ C :=
      ⟨dg.maps (a'.maps hx),fun u => (e (hc u)).2 hy⟩
    have b' : a x = g (a x) :=
      dg.inj (a'.maps hx) hga.1 ((H.symm sdiff_subset).last_fixed hga).symm
    exact (e (ha.maps hx)).2 (b'.symm ▸ hy)

end Brunnian
