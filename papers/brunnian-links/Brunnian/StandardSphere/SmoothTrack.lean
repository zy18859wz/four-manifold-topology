module

public import Brunnian.StandardSphere.Track
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth ambient isotopies in Mathlib's sphere structure

A smooth clock on the real line takes values in the closed unit interval
and agrees with the endpoint labels. It turns a closed-interval motion
into a smooth real-parameter family. Restriction gives the converse.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardSphere
open Appendix Set Function Topology Manifold Real
open scoped Manifold ContDiff

variable {n : ℕ} {R : Set (S n)} {a : ℝ × V → ℝ × V} {f : Times × S n → S n}

/-- Smooth real time with values in the interval and prescribed endpoints. -/
def clock (t : ℝ) : Times :=
  ⟨(1 - cos (π*t))/2,by
    constructor
    · linarith [cos_le_one (π*t)]
    · linarith [neg_one_le_cos (π*t)]⟩

@[simp] theorem clock_zero : clock 0 = 0 := by
  apply Subtype.ext
  change (1 - cos (π*0))/2 = 0
  simp

@[simp] theorem clock_one : clock 1 = 1 := by
  apply Subtype.ext
  change (1 - cos (π*1))/2 = 1
  norm_num

theorem clock_smooth : ContDiff ℝ ∞ (fun t => (clock t).val) := by
  change ContDiff ℝ ∞ (fun t => (1 - cos (π*t))/2)
  fun_prop

abbrev timeModel (n : ℕ) := (𝓘(ℝ, ℝ)).prod (𝓡 n)

theorem smooth_after_clock (hn : n < 10) (h : Traces a f)
    (ha : SmoothOn a (TrackSpace (sphere n))) :
    ContMDiff (timeModel n) (𝓡 n) ∞ (fun z : ℝ × S n => f (clock z.1,z.2)) := by
  let q (z : ℝ × S n) := ((clock z.1).val,point z.2)
  have hq : ContMDiff (timeModel n) 𝓘(ℝ, ℝ × V) ∞ q :=
    (clock_smooth.contMDiff.comp contMDiff_fst).prodMk_space
      ((point_smooth n).comp contMDiff_snd)
  have hmem (z : ℝ × S n) : q z ∈ TrackSpace (sphere n) :=
    ⟨(clock z.1).property,point_mem hn _⟩
  have hk : ContMDiff (timeModel n) 𝓘(ℝ, ℝ × V) ∞ (a ∘ q) := by
    intro z
    obtain ⟨U,ho,hu,g,hg,eg⟩ := ha _ (hmem z)
    have hs := (hg.contDiffAt (ho.mem_nhds hu)).contMDiffAt.comp z (hq z)
    apply hs.congr_of_eventuallyEq
    filter_upwards [(ho.preimage hq.continuous).mem_nhds hu] with y hy
    exact eg ⟨hmem y,hy⟩
  rw [into_iff hn]
  have eq : point ∘ (fun z : ℝ × S n => f (clock z.1,z.2)) = Prod.snd ∘ a ∘ q :=
    funext fun z => (congrArg Prod.snd (h (clock z.1) z.2)).symm
  rw [eq]
  exact contDiff_snd.contMDiff.comp hk

theorem smooth_expressTrack (hn : n < 10) {u : ℝ × S n → S n}
    (h : ContMDiff (timeModel n) (𝓡 n) ∞ u) :
    SmoothOn (expressTrack (fun z => u (z.1.val,z.2))) (TrackSpace (sphere n)) := by
  rintro ⟨t,x⟩ ⟨_,hx⟩
  obtain ⟨z,rfl⟩ := (full hn).ge hx
  let U : Set (ℝ × V) := Prod.snd ⁻¹' radialDomain hn
  let q (y : ℝ × V) := (y.1,radial hn z y.2)
  have hfst : ContMDiffOn 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ) ∞ Prod.fst U :=
    contDiff_fst.contMDiff.contMDiffOn
  have hq : ContMDiffOn 𝓘(ℝ, ℝ × V) (timeModel n) ∞ q U :=
    hfst.prodMk ((radial_smooth hn z).comp contDiff_snd.contMDiff.contMDiffOn Subset.rfl)
  have hs := (point_smooth n).comp_contMDiffOn (h.comp_contMDiffOn hq)
  refine ⟨U,(radial_open hn).preimage continuous_snd,point_radial hn z,
    fun y => (y.1,point (u (q y))),(hfst.prodMk_space hs).contDiffOn,?_⟩
  rintro ⟨r,v⟩ ⟨⟨hr,hv⟩,_⟩
  obtain ⟨w,rfl⟩ := (full hn).ge hv
  change _ = (r,point (u (r,radial hn z (point w))))
  rw [radial_point]
  exact express_traces hn (fun y => u (y.1.val,y.2)) ⟨r,hr⟩ w

def restrictMotion (J : SmoothMotion n) : TopologicalMotion n where
  atTime t := (J.atTime t.val).toHomeomorph
  start := J.start
  continuous := J.smooth.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  continuous_inv := J.smooth_inv.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem realize_smooth (hn : n < 10) (J : SmoothMotion n)
    (fix : ∀ t, ∀ x ∈ R, J.atTime t x = x) :
    ∃ H : Motion true (sphere n) (point '' R),
      Traces H.F (fun z => J.atTime z.1.val z.2) ∧
      Traces H.G (fun z => (J.atTime z.1.val).symm z.2) :=
  realize_tracks hn (restrictMotion J) (fun t => fix t.val)
    (fun _ => smooth_expressTrack hn J.smooth) (fun _ => smooth_expressTrack hn J.smooth_inv)

theorem smooth_slice {u : ℝ × S n → S n} (h : ContMDiff (timeModel n) (𝓡 n) ∞ u)
    (t : ℝ) : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun x => u (t,x)) := by
  have k : ContMDiff (𝓡 n) (timeModel n) ∞ (fun x : S n => (t,x)) :=
    contMDiff_const.prodMk contMDiff_id
  exact h.comp k

/-- The whole smooth motion reparametrizes by the same clock in both directions. -/
theorem recover_smooth (hn : n < 10) (H : Motion true (sphere n) (point '' R)) :
    ∃ J : SmoothMotion n,
      (∀ t (x : S n), H.F ((clock t).val,point x) = ((clock t).val,point (J.atTime t x))) ∧
      (∀ t (x : S n), H.G ((clock t).val,point x) = ((clock t).val,point ((J.atTime t).symm x))) ∧
      ∀ t, ∀ x ∈ R, J.atTime t x = x := by
  obtain ⟨K,hf,hg,fix⟩ := recover_top hn H
  have sf := smooth_after_clock hn hf (H.forward.smooth rfl)
  have sg := smooth_after_clock hn hg (H.backward.smooth rfl)
  let d (t : ℝ) : S n ≃ₘ⟮𝓡 n, 𝓡 n⟯ S n :=
    ⟨(K.atTime (clock t)).toEquiv,smooth_slice sf t,smooth_slice sg t⟩
  have start (x : S n) : d 0 x = x := by
    change K.atTime (clock 0) x = x
    rw [clock_zero,K.start]
  exact ⟨⟨d,start,sf,sg⟩,fun t => hf (clock t),fun t => hg (clock t),fun t => fix (clock t)⟩

end Brunnian.StandardSphere
