module

public import Brunnian.Pairs.Retraction

/-!
# Smooth extension from two intersecting subsets

First prescribe a smooth ambient map on the chosen side A. Give a second
smooth ambient prescription on the transverse surface T. Where they agree
on A ∩ T, the difference can be pulled back under a local retraction to T
that respects A. Adding this correction preserves the prescription on A.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Pairs
open Set Function Filter Topology Branched Partner
open scoped ContDiff

variable {X C A T : Region} {f g : V → V}

/-- Extend two compatible ambient prescriptions near the compact seam.
Only T must be closed, and only the germs on the seam are used. -/
theorem simultaneous (cc : IsCompact C) (ht : IsClosed T) (ax : A ⊆ X) (tx : T ⊆ X)
    (s : ∀ x ∈ C ∩ T, Straight X A T x)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (e : ∀ x ∈ C ∩ T, g =ᶠ[𝓝[A ∩ T] x] f) :
    ∃ k : V → V, ContDiff ℝ ∞ k ∧ (∀ x ∈ C, k =ᶠ[𝓝[A] x] f) ∧
      ∀ x ∈ C ∩ T, k =ᶠ[𝓝[T] x] g := by
  classical
  let r : V → V := fun y => if y ∈ T then g y else f y
  have a (x) (hx : x ∈ C) : r =ᶠ[𝓝[A] x] f := by
    by_cases h : x ∈ T
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (eventually_nhdsWithin_iff.mp (e x ⟨hx,h⟩))] with y hy k
      exact ite_eq_right_iff.mpr (fun u => k ⟨hy,u⟩)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (ht.isOpen_compl.mem_nhds h)]
        with y hy using ite_eq_right hy
  have b : EqOn r g T := fun _ hy => ite_eq_left hy
  have loc (x) (hx : x ∈ C) : ∃ U : Region, IsOpen U ∧ x ∈ U ∧
      ∃ p : V → V, ContDiffOn ℝ ∞ p U ∧ EqOn p r ((A ∪ T) ∩ U) := by
    by_cases h : x ∈ T
    · obtain ⟨ρ,d,fix,sub⟩ := (s x ⟨hx,h⟩).retract ax tx
      have m : ρ x = x := mem_of_mem_nhdsWithin h fix
      have t : Tendsto ρ (𝓝[A] x) (𝓝[A ∩ T] x) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,sub.mono fun _ hy => ⟨hy.2,hy.1⟩⟩
        simpa only [m] using (d.continuous.continuousWithinAt : ContinuousWithinAt ρ A x).tendsto
      let u := fun y => f y + (g (ρ y) - f (ρ y))
      have eg : u =ᶠ[𝓝[A ∪ T] x] r := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp
            (t.eventually (e x ⟨hx,h⟩))),
          mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp (a x hx)),
          mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp fix)] with y hy q p v
        rcases hy with w | w
        · simp only [u,q w,sub_self,add_zero,p w]
        · simp only [u,v w,id_eq,b w]
          abel
      obtain ⟨U,hu,hxU,k⟩ := open_near eg
      exact ⟨U,hu,hxU,u,(hf.add ((hg.comp d).sub (hf.comp d))).contDiffOn,k⟩
    · exact ⟨Tᶜ,ht.isOpen_compl,h,f,hf.contDiffOn,fun _ hy => (ite_eq_right hy.2).symm⟩
  obtain ⟨k,hk,d⟩ := ambient_extension cc loc
  exact ⟨k,hk,fun x hx => ((d x hx).filter_mono
      (nhdsWithin_mono x subset_union_left)).trans (a x hx),
    fun x hx => ((d x hx.1).filter_mono (nhdsWithin_mono x subset_union_right)).trans
      (eventually_mem_nhdsWithin.mono (fun _ hy => b hy))⟩

end Brunnian.Pairs
