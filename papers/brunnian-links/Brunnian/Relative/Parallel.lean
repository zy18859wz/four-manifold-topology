module

public import Brunnian.Relative.Moving

/-!
# Equivalence of the product and hemispherical definitions of standard disks

Both descriptions allow an arbitrary ambient diffeomorphism. The product
description allows arbitrary distinct interior points of the first factor.
There is no framing, boundary marking or orientation requirement.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits Stereo Fibers

variable {ι : Type} [Finite ι] {Δ : ι → Region}

/-- A parallel system in the product of closed disks, using the smooth
rounding certified by Fibers.top, Fibers.boundary and Fibers.off_corner. -/
def ParallelDisks (Δ : ι → Region) : Prop :=
  ∃ (q : ι → ℝ × ℝ) (f : V → V), Injective q ∧ (∀ i, norm2 (q i) < 1) ∧
    IsDiff f (disk 4) (disk 4) ∧ (∀ i, Δ i ⊆ disk 4) ∧
    ∀ i, f '' Δ i = Fibers.round '' fiber (q i)

theorem ParallelDisks.standard (h : ParallelDisks Δ) (P : NeatExtension) : StandardDisks Δ := by
  obtain ⟨q,f,hq,small,hf,sub,im⟩ := h
  obtain ⟨k,hk⟩ := choose_slope hq
  obtain ⟨H,e⟩ := straighten P small hk
  refine ⟨⟨_,hk,fun i => slope_small (small i) k,_,
    (H.diff (empty_subset _)).comp (chart_plus.comp hf),sub,fun i => ?_⟩⟩
  rw [image_comp,image_comp,im,← image_comp (ball 1)]
  exact e i

theorem StandardDisks.parallel (h : StandardDisks Δ) (P : NeatExtension) : ParallelDisks Δ := by
  obtain ⟨c⟩ := h
  let q := fun i => (c.t i,(0:ℝ))
  have inj : Injective q := fun _ _ e => c.inj (congrArg Prod.fst e)
  have small (i) : norm2 (q i) < 1 := by
    obtain ⟨a,b⟩ := abs_lt.mp (c.small i)
    simp only [q,norm2]
    nlinarith
  have s (i : ι) : slope 0 (q i) = c.t i := by simp [Fibers.slope,q]
  have hk : Injective (fun i => slope 0 (q i)) := by
    simpa only [s] using c.inj
  obtain ⟨H,e⟩ := straighten P small hk
  have d := (H.diff (empty_subset _)).comp chart_plus
  obtain ⟨b,hb,hl,_⟩ := d.inverse_exists
  refine ⟨q,_,inj,small,hb.comp c.diff,c.subset,fun i => ?_⟩
  rw [image_comp,c.image]
  apply LeftInvOn.undo_image hl
  · exact (image_mono (show fiber (q i) ⊆ block from fun _ hx => hx.1)).trans
      maps_round.image_subset
  · rw [image_comp,← image_comp (ball 1),← s i]
    exact e i

theorem standard_iff_parallel (P : NeatExtension) : StandardDisks Δ ↔ ParallelDisks Δ :=
  ⟨fun h => h.parallel P,fun h => h.standard P⟩

/-- Standard disk systems exist for every finite number of components,
including zero. This requires no geometric input. -/
theorem standard_exists (ι : Type) [Finite ι] : ∃ Δ : ι → Region, StandardDisks Δ := by
  let _ := Fintype.ofFinite ι
  let n := Fintype.card ι
  let b : ι ≃ Fin n := Fintype.equivFin ι
  let t := fun i : ι => ((b i).val : ℝ) / ((n : ℝ) + 1)
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hi : Injective t := by
    intro i j hij
    apply b.injective
    apply Fin.ext
    have he : ((b i).val : ℝ) = (b j).val := (div_left_inj₀ hp.ne').mp hij
    exact_mod_cast he
  have hs (i) : |t i| < 1 := by
    unfold t
    rw [abs_of_nonneg (by positivity),div_lt_one hp]
    have h : ((b i).val : ℝ) < n := by exact_mod_cast (b i).isLt
    linarith
  let D := fun i => disk 4 ∩ (ball 1) ⁻¹' front (t i)
  refine ⟨D,⟨⟨t,hi,hs,_,chart_plus,fun _ => inter_subset_left,fun i => ?_⟩⟩⟩
  change ball 1 '' (disk 4 ∩ (ball 1) ⁻¹' front (t i)) = _
  rw [image_inter_preimage,chart_plus.image]
  exact inter_eq_self_of_subset_right inter_subset_right

end Brunnian.Relative

