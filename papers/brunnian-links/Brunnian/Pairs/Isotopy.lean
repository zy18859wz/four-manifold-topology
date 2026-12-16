module

public import Brunnian.Background.SupportedIsotopy
public import Brunnian.Pairs.Chart
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Isotopy extension with a fixed interior submanifold

This is the supported form of isotopy extension with the velocity tangent
to a marked submanifold. See Hirsch, *Differential Topology*, Chapter 8
§1 and the boundary discussion in Background/SupportedIsotopy.

The mark lies in the ambient interior. Only full-dimensional pieces
may meet it, and the boundary of each such piece must meet it neatly.
In simultaneous charts the extended velocity has vanishing normal
components on the coordinate subspace. One can enforce this in the
velocity-field construction by subtracting the unwanted components on
the projection to that subspace. The projection preserves the prescribed
half-space. Cutoffs and partitions of unity preserve tangency.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Filter Topology Branched

namespace Extension

/-- Every material point remains in the marked submanifold throughout
or misses it throughout. At a point on the mark the actual derivative
is tangent, including the one-sided derivatives at the end times. -/
structure MarkedTrack (m n k : ℕ) (A X T : Region) (F : ℝ × V → V) : Prop where
  constant : ∀ x ∈ A, ∀ t ∈ Times, F (t,x) ∈ T ↔ F (0,x) ∈ T
  velocity : ∀ x ∈ A, ∀ t ∈ Times, F (t,x) ∈ T →
    ∃ v, HasDerivWithinAt (fun s => F (s,x)) v Times t ∧ Velocity T (F (t,x)) v
  full : ∀ x ∈ A, F (0,x) ∈ T → m = n
  transverse : ∀ t ∈ Times, ∀ x ∈ edge m A, F (t,x) ∈ T →
    ∃ f, NearDiff f X (plane n) (F (t,x)) ∧
      NearDiff f ((fun y => F (t,y)) '' A) (half n) (F (t,x)) ∧
      NearDiff f T (plane k) (F (t,x)) ∧ f (F (t,x)) 0 = 0

theorem marked_velocity {A T : Region} {F : ℝ × V → V} {k : ℕ} {t : ℝ} {x : V}
    (h : SmoothOn F (TrackSpace A)) (hx : x ∈ A) (ht : t ∈ Times)
    (hi : F (t,x) ∈ inside k T) (m : ∀ s ∈ Times, F (s,x) ∈ T) :
    ∃ v, HasDerivWithinAt (fun s => F (s,x)) v Times t ∧ Velocity T (F (t,x)) v := by
  obtain ⟨U,hu,hiU,p,hp,b⟩ := h (t,x) ⟨ht,hx⟩
  obtain ⟨O,r,ho,hO,hr,fix,proj⟩ := Partner.small_retract hi
  let e := fun s : ℝ => (s,x)
  let g := p ∘ e
  have hg : DifferentiableAt ℝ g t :=
    ((hp.contDiffAt (hu.mem_nhds hiU)).differentiableAt (by simp)).comp t
      (show DifferentiableAt ℝ e t by unfold e; fun_prop)
  let q := r ∘ g
  have d : DifferentiableAt ℝ q t := (hr.differentiable (by simp) _).comp t hg
  have a : (fun s => F (s,x)) =ᶠ[𝓝[Times] t] q := by
    have he : Continuous e := by unfold e; fun_prop
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (he.continuousAt.preimage_mem_nhds (hu.mem_nhds hiU))] with s hs hsU
    have w : F (s,x) = g s := b ⟨⟨hs,hx⟩,hsU⟩
    rw [show q s = r (g s) from rfl,← w,fix (m s hs)]
    rfl
  refine ⟨deriv q t,d.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq_of_mem a ht,
    fun s => q (t+s),?_,?_,?_⟩
  · change q (t+0) = F (t,x)
    rw [add_zero]
    exact (a.eq_of_nhdsWithin ht).symm
  · exact HasDerivAt.comp_const_add t 0 (by rw [add_zero]; exact d.hasDerivAt)
  · have gt : g t ∈ O := by
      change p (t,x) ∈ O
      rw [← b ⟨⟨ht,hx⟩,hiU⟩]
      exact hO
    have c : Tendsto (fun s : ℝ => t+s) (𝓝 0) (𝓝 t) := by
      have a : Continuous (fun s : ℝ => t+s) := by fun_prop
      simpa only [add_zero] using a.tendsto 0
    filter_upwards [c.eventually (hg.continuousAt.eventually (ho.eventually_mem gt))]
      with s hs using proj hs

end Extension

/-- A finite family of compact tracks, with a smooth marked submanifold
in the interior. The full isotopy preserves it at all times. -/
def SupportedMarkedIsotopyExtension : Prop :=
  ∀ {m n k : ℕ} {A : Body m} {X : Body n} {T : Region}, A.Compact →
    1 ≤ k → k ≤ n → IsClosed T → T ⊆ inside n X.pts → inside k T = T →
    ∀ {U : Region}, IsOpen U → ∀ {ι : Type} [Finite ι] {F : ι → ℝ × V → V},
    (∀ i, SmoothOn (F i) (TrackSpace A.pts)) →
    (∀ t ∈ Times, Curve.System A.pts X.pts (Curve.atTime F t)) →
    (∀ i, Extension.MarkedTrack m n k A.pts X.pts T (F i)) →
    (∀ i, ∀ x ∈ A.pts, Extension.Stationary A.pts (F i) x ∨
      ((∀ t ∈ Times, F i (t,x) ∈ U) ∧
       ((∀ t ∈ Times, F i (t,x) ∈ inside n X.pts) ∨
        Extension.NeatAt A.pts (edge m A.pts) (edge n X.pts) (F i) x))) →
    ∃ C : Region, IsCompact C ∧ C ⊆ X.pts ∩ U ∧
      ∃ H : Motion true X.pts (X.pts \ C),
        (∀ t ∈ Times, ∀ i, ∀ x ∈ A.pts,
          H.F (t,Curve.atTime F 0 i x) = (t,Curve.atTime F t i x)) ∧
        ∀ t ∈ Times, (fun y => (H.F (t,y)).2) '' T = T

theorem SupportedMarkedIsotopyExtension.plain (h : SupportedMarkedIsotopyExtension) :
    SupportedIsotopyExtension := by
  intro m n A X ca U hu ι inst F smooth emb move
  have empty : inside n ∅ = ∅ := Subset.antisymm inside_subset (empty_subset _)
  have mark (i) : Extension.MarkedTrack m n n A.pts X.pts ∅ (F i) := by
    constructor <;> simp
  obtain ⟨C,k,l,H,e,_⟩ := h (X := X) ca X.manifold.1 le_rfl isClosed_empty
    (empty_subset _) empty hu smooth emb mark move
  exact ⟨C,k,l,H,e⟩

end Brunnian
