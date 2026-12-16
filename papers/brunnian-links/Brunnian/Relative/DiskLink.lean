module

public import Brunnian.Relative.Satellite
public import Brunnian.Geometry.Alexander
public import Brunnian.Geometry.Transport

/-! # The satellite disks in the original four-ball and the fixed cap -/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits

variable {ι : Type} {Δ : ι → Region} {M : Four} {K : Tubed M} {w : FreeGroup ι}
    {U D : LinkData ι} {c : StandardChart Δ} {S : Satellite K w U D} {g : V → V}

namespace StandardChart

variable (c : StandardChart Δ)

/-- The actual disks in the same four-ball as Δ. -/
def cut (D : LinkData ι) (i : ι) := disk 4 ∩ c.chart ⁻¹' upper D i

theorem cut_sub (D : LinkData ι) (i : ι) : c.cut D i ⊆ disk 4 := inter_subset_left

theorem cut_image (D : LinkData ι) (i : ι) : c.chart '' c.cut D i = upper D i := by
  rw [cut, image_inter_preimage, c.diff.image, inter_eq_self_of_subset_right (upper_sub D i)]

theorem on_edge (P : DiskFacts) : c.chart '' sphere 3 = equator := by
  rw [← P.edge4, ← boundary_plus P]
  exact c.diff.image_edge 4

theorem cut_complement (D : LinkData ι) :
    IsDiff c.chart (openDisks (c.cut D)) (int4 plus \ ⋃ i, upper D i) := by
  have hi : IsDiff c.chart (int4 (disk 4)) (int4 plus) := c.diff.on_inside 4
  apply hi.toIsEmb.on_image sdiff_subset
  have hsub : (⋃ i, c.cut D i) ⊆ disk 4 := iUnion_subset (c.cut_sub D)
  have he : c.chart '' (⋃ i, c.cut D i) = ⋃ i, upper D i := by
    rw [image_iUnion]
    exact iUnion_congr (c.cut_image D)
  rw [hi.inj.image_sdiff, c.diff.inj.image_inter inside_subset hsub, hi.image, he]
  ext y
  simp only [mem_sdiff, mem_inter_iff]
  tauto

theorem original_complement :
    IsDiff c.chart (openDisks Δ) (int4 plus \ omitted c.t) := by
  have hi : IsDiff c.chart (int4 (disk 4)) (int4 plus) := c.diff.on_inside 4
  have hsub : (⋃ i, Δ i) ⊆ disk 4 := iUnion_subset c.subset
  have he : c.chart '' (⋃ i, Δ i) = ⋃ i, front (c.t i) := by
    rw [image_iUnion]
    exact iUnion_congr c.image
  apply hi.toIsEmb.on_image sdiff_subset
  rw [hi.inj.image_sdiff, c.diff.inj.image_inter inside_subset hsub, hi.image, he]
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    exact ⟨hx,((removed_front c.t).le ⟨inside_subset hx, fun h => hn ⟨hx,h⟩⟩).2⟩
  · rintro ⟨hx,hn⟩
    exact ⟨hx,fun h => ((removed_front c.t).ge ⟨inside_subset hx,hn⟩).2 h.2⟩

theorem return_isotopy {κ : Type} (P : DiskFacts) (D : LinkData ι) (a : κ → ι)
    (h : Isotopic true plus equator (fun i => front (c.t (a i))) (fun i => upper D (a i))) :
    Isotopic true (disk 4) (sphere 3) (fun i => c.cut D (a i)) (fun i => Δ (a i)) := by
  obtain ⟨k,hk,hl,_⟩ := c.diff.inverse_exists
  have he := LeftInvOn.undo_image hl (sphere_disk_subset 3) (c.on_edge P)
  have hs (i : κ) : front (c.t (a i)) ⊆ plus := inter_subset_right
  have eq := h.transport hk equator_sub he hs
  have h1 : (fun i => k '' front (c.t (a i))) = (fun i => Δ (a i)) :=
    funext fun i => LeftInvOn.undo_image hl (c.subset _) (c.image _)
  have h2 : (fun i => k '' upper D (a i)) = (fun i => c.cut D (a i)) :=
    funext fun i => LeftInvOn.undo_image hl (c.cut_sub _ _) (c.cut_image _ _)
  rw [h1,h2] at eq
  exact eq.symm (sphere_disk_subset 3) (fun _ => c.subset _)

end StandardChart

namespace InFront

variable (h : InFront c S)
include h

theorem link (P : DiskFacts) (face : bd4 cap = seam) : DiskLink (c.cut D) :=
  disk_link P c.diff (c.cut_sub D) (c.cut_image D) (h.positive face)

theorem boundary (P : DiskFacts) (face : bd4 cap = seam) (i : ι) :
    c.cut D i ∩ sphere 3 = Δ i ∩ sphere 3 := by
  apply (c.diff.inj.image_eq_image_iff (inter_subset_left.trans (c.cut_sub _ _))
    (inter_subset_left.trans (c.subset _))).mp
  rw [c.diff.inj.image_inter (c.cut_sub _ _) (sphere_disk_subset 3),
    c.diff.inj.image_inter (c.subset _) (sphere_disk_subset 3), c.cut_image, c.on_edge P,
    c.image, h.trace face]

theorem capped (P : DiskFacts) (face : bd4 cap = seam) :
    (c.double P).capWith Δ (c.cut D) = D.L := by
  funext i
  change c.chart '' c.cut D i ∪ (mirror ∘ c.chart) '' Δ i = _
  rw [c.cut_image, ← h.front_image face, image_comp, c.image, mirror_front, h.split i]

theorem topological (P : DiskFacts) (face : bd4 cap = seam) (m : S.Matches g) :
    Isotopic false (disk 4) (sphere 3) (c.cut D) Δ := by
  obtain ⟨k,hk,hl,_⟩ := c.diff.inverse_exists
  have eh := hk.top.comp ((h.matches_upper m).comp c.diff.top)
  have fix : EqOn (k ∘ g ∘ c.chart) id (sphere 3) := by
    intro x hx
    have hm : c.chart x ∈ equator := (c.on_edge P).le (mem_image_of_mem _ hx)
    rw [comp_apply,comp_apply,h.matches_fix m hm.2,id_eq]
    exact hl (sphere_disk_subset 3 hx)
  obtain ⟨H,hH⟩ := alexander_trick eh fix
  apply Isotopic.symm _ (sphere_disk_subset 3) c.subset
  refine ⟨H,fun i => ?_⟩
  rw [image_congr (hH.mono (c.subset i)),image_comp,image_comp,c.image,h.matches_front face m]
  exact LeftInvOn.undo_image hl (c.cut_sub D i) (c.cut_image D i)

end InFront
end Brunnian.Relative

