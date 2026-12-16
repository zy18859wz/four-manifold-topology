module

public import Brunnian.DiskProduct.DoubledTubes
public import Brunnian.DiskProduct.BoundaryTube
public import Brunnian.Relative.Systems

/-!
# Arbitrary parallel disk systems in prescribed doubling charts

Choose the centers from any parallel presentation of a disk system.
Pulling both doubling charts back by the same change of coordinates
preserves the disks in each hemisphere, including their common boundary.
In particular the product calculation applies when the double has been
put in the standard smoothly spanned position.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function Relative

variable {ι : Type} [Finite ι] {L : ι → Region}

theorem presentation (p : ParallelDisks L) {ε : ℝ} (he : 0 < ε) :
    ∃ (H : Holes ι) (g : V → V), (∀ i, H.r i < ε) ∧
      IsDiff g (disk 4) (disk 4) ∧ ∀ i, g '' H.Δ i = L i := by
  obtain ⟨q,f,hq,small,hf,sub,im⟩ := p
  let z := fun i => Complex.mk (q i).1 (q i).2
  have e (i) : coord (z i) = q i := rfl
  have inj : Injective z := fun _ _ a => hq (congrArg coord a)
  have b (i) : ‖z i‖ < 1 := by
    have a := norm_square (z i)
    rw [e] at a
    nlinarith [small i]
  obtain ⟨H,s,k,_,hs,h⟩ := Holes.choose inj b he
  obtain ⟨g,hg,hl,_⟩ := hf.inverse_exists
  refine ⟨H,g,fun i => (h i).trans_lt hs,hg,fun i => ?_⟩
  apply LeftInvOn.undo_image hl (sub i)
  rw [im,Holes.Δ,k,e]

def rechart (d : DoubleChart) {g : V → V} (h : IsDiff g (disk 4) (disk 4)) : DoubleChart where
  north := d.north ∘ g
  south := d.south ∘ g
  northDiff := d.northDiff.comp h
  southDiff := d.southDiff.comp h
  same := by
    intro x hx
    have a := h.image_edge 4
    rw [show Brunnian.edge 4 (disk 4) = sphere 3 from standard_disks.edge4] at a
    exact d.same (a.le (mem_image_of_mem _ hx))

theorem match_charts (p : ParallelDisks L) (d : DoubleChart) {ε : ℝ} (he : 0 < ε) :
    ∃ (H : Holes ι) (e : DoubleChart), (∀ i, H.r i < ε) ∧
      displayed e.north H.Δ = displayed d.north L ∧
      displayed e.south H.Δ = displayed d.south L ∧
      e.capWith H.Δ H.Δ = d.capWith L L := by
  obtain ⟨H,g,hs,hg,im⟩ := presentation p he
  refine ⟨H,rechart d hg,hs,?_,?_,?_⟩
  · funext i
    exact (image_comp d.north g (H.Δ i)).trans (by rw [im];rfl)
  · funext i
    exact (image_comp d.south g (H.Δ i)).trans (by rw [im];rfl)
  · funext i
    change (d.north ∘ g) '' H.Δ i ∪ (d.south ∘ g) '' H.Δ i = _
    rw [image_comp,image_comp,im]
    rfl

theorem standard_position (p : ParallelDisks L) (c : StandardChart L) {ε : ℝ} (he : 0 < ε) :
    ∃ (H : Holes ι) (e : DoubleChart), (∀ i, H.r i < ε) ∧
      DiskTubes (displayed c.chart L) (H.tube e.north) ∧
      (∀ i, H.doubled e i '' belt = (c.double standard_disks).capWith L L i) ∧
      Spanned (fun i => H.doubled e i '' belt) (sphere 4) := by
  obtain ⟨H,e,r,n,_,a⟩ := match_charts p (c.double standard_disks) he
  have b : (fun i => H.doubled e i '' belt) = (c.double standard_disks).capWith L L := by
    funext i
    rw [H.doubled_core,a]
  refine ⟨H,e,r,?_,congrFun b,?_⟩
  · have t := H.disk_tubes e.northDiff
    rw [n] at t
    exact t
  · rw [b,c.doubled]
    exact c.unlink

end Brunnian.DiskProduct
