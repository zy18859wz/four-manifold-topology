module

public import Brunnian.Relative.Systems
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Inward curves in a neat face chart

For an equatorial point the chart gives a differentiable curve that
stays in the disk for small positive times and has positive linear
height there.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative.FaceChart
open Set Function Topology Filter KnotUnits Stereo
open scoped ContDiff

variable {z : V} {D : Region}

def arc (z : V) (t : ℝ) : V := Real.sqrt (1 - t^2) • z + t • pt 0 0 1 0 0

@[simp] theorem arc_zero (z : V) : arc z 0 = z := by simp [arc]

theorem arc_diff (z : V) : DifferentiableAt ℝ (arc z) 0 := by
  have h : ContDiffAt ℝ ∞ (fun t : ℝ => Real.sqrt (1 - t^2)) 0 :=
    (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (by simp)
  exact ((h.smul contDiffAt_const).add (contDiffAt_id.smul contDiffAt_const)).differentiableAt
    (by simp)

theorem arc_inside (hz : z ∈ curved ∩ flat) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), arc z t ∈ curved ∧ arc z t 2 = t := by
  have zero : z 2 = 0 := hz.2.2
  have small : ∀ᶠ t in 𝓝[≥] (0 : ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,small] with t ht hlt
  have pos : 0 ≤ t := ht
  have e : arc z t 2 = t := by
    change Real.sqrt (1 - t^2) * z 2 + t * 1 = t
    rw [zero,mul_zero,zero_add,mul_one]
  refine ⟨⟨⟨?_,?_⟩,pos.trans e.ge⟩,e⟩
  · intro i hi
    have h : pt 0 0 1 0 0 i = 0 := by
      unfold pt
      split_ifs <;> first | rfl | omega
    change Real.sqrt (1-t^2) * z i + t * pt 0 0 1 0 0 i = 0
    rw [h,hz.1.1.1 i hi,mul_zero,mul_zero,add_zero]
  · have h := hz.1.1.2
    rw [sq3,zero] at h
    rw [sq3,e]
    change (Real.sqrt (1-t^2) * z 0 + t*0)^2 +
      (Real.sqrt (1-t^2) * z 1 + t*0)^2 + t^2 = 1
    rw [mul_zero,add_zero,add_zero,mul_pow,mul_pow,Real.sq_sqrt (by nlinarith)]
    linear_combination (1 - t^2) * h

theorem inward (d : FaceChart D) {y : V} (hy : y ∈ D ∩ equator) :
    ∃ (v : ℝ → V) (c : ℝ), 0 < c ∧ DifferentiableAt ℝ v 0 ∧ v 0 = y ∧
      ∀ᶠ t in 𝓝[≥] (0 : ℝ), v t ∈ D ∧ v t 2 = c * t := by
  obtain ⟨z,hz,rfl⟩ := d.diff.onto hy.1
  have p : z ∈ curved ∩ flat := ⟨hz,curved_subset hz,(d.proper _ hz).mp hy.2⟩
  obtain ⟨c,hc,U,hu,sub,height⟩ := d.height
  obtain ⟨W,hw,zw,A,sA,eA⟩ := d.emb.smooth z hz
  have da := (sA.contDiffAt (hw.mem_nhds zw)).differentiableAt (by simp)
  have da' : DifferentiableAt ℝ A (arc z 0) := by rw [arc_zero]; exact da
  refine ⟨A ∘ arc z,c,hc,da'.comp _ (arc_diff z),?_,?_⟩
  · rw [comp_apply,arc_zero,eA ⟨hz,zw⟩]
  · have h : ∀ᶠ t in 𝓝 (0 : ℝ), arc z t ∈ U ∩ W :=
      (arc_diff z).continuousAt.eventually
        ((hu.inter hw).eventually_mem (by rw [arc_zero]; exact ⟨sub p,zw⟩))
    filter_upwards [arc_inside p,h.filter_mono nhdsWithin_le_nhds] with t ht hw'
    rw [comp_apply,← eA ⟨ht.1,hw'.2⟩,height _ ⟨ht.1,hw'.1⟩,ht.2]
    exact ⟨d.diff.maps ht.1,rfl⟩

end Brunnian.Relative.FaceChart
