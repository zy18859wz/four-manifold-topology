module

public import Brunnian.Disk.Radial

/-! # The collar comparison for arbitrary finite disk systems -/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function Fibers ContinuousMap Tube

variable {ι : Type} [Finite ι] {L : ι → Region} {u : ι → V → V}

theorem DiskTubes.radial (h : DiskTubes L u) {R : ℝ} (hr : 0 < R) (ht : R < 1) :
    Diffeomorphic (int4 (installed u (sharp R))) (int4 plus \ ⋃ i, L i) ∧
      ∃ e : ↥(installed u (sharp R)) ≃ₕ ↥(plus \ ⋃ i, L i), ∀ x, (e x).val = x.val := by
  obtain ⟨p,r,rfl,q,fix⟩ := Rise.prescribed hr ht
  have top := fix 1 q.le
  have e (t : ℝ) (z : V) (hz : z ∈ aperture 0) (b : r ≤ fstSq z) : p.inflate t z = z :=
    p.inflate_eq t hz (fix _ b)
  have a := sharp_sub hr
  have d := install_diff h (open_sub 0) ((open_sharp _).trans a) q (e 1) (p.inflate_diff top)
  have m (t : ℝ) (w : t ∈ Times) : MapsTo (p.inflate t) (aperture 0) (aperture 0) :=
    fun _ hz => p.inflate_mem top w hz
  have c := install_deformation h (open_sub 0) a q (H := p.inflate)
    (fun _ _ => e _) p.inflate_smooth.continuousOn p.inflate_start
    ((p.inflate_maps top).mono_right (open_sharp _)) m (fun _ w _ hz => p.inflate_sharp top w hz)
  rw [puncture_eq,punctured_eq h] at c
  have diff := d.on_inside 4
  rw [puncture_eq] at diff
  change IsDiff _ (int4 _) (int4 _) at diff
  rw [punctured_inside h,sharp_inside h hr] at diff
  exact ⟨Diffeomorphic.symm ⟨_,diff⟩,c⟩

/-- Arbitrary prescribed neat disk tubes. The smooth comparison and
the homotopy equivalence by literal inclusion need no external inputs. -/
theorem standard_disk_collars : DiskCollars := by
  intro ι inst L u h
  obtain ⟨w,a,d,p,q,e⟩ := h.enlarge
  rw [raw_eq d p q.le e]
  exact d.radial (by positivity) (by nlinarith)

end Brunnian.Relative
