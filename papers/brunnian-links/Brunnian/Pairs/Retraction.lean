module

public import Brunnian.Pairs.Chart

/-!
# A local retraction preserving the chosen side

The compatible chart may be followed by projection to the first two
coordinates. The first coordinate detects the side and is unchanged.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Pairs
open Set Function Filter Topology Branched Partner
open scoped ContDiff

variable {X Y A T : Region} {x : V} {f : V → V}

theorem smooth_near (d : NearDiff f X Y x) :
    ∃ F : V → V, ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝[X] x] f := by
  obtain ⟨U,_,hu,_,hx,h⟩ := d
  obtain ⟨W,hw,hxW,g,hg,eg⟩ := h.smooth _ hx
  obtain ⟨F,hF,e⟩ := ambient_extension (f := f) (A := X)
    (isCompact_singleton (x := x)) (by
      rintro _ rfl
      exact ⟨_,hu.inter hw,⟨hx.2,hxW⟩,g,hg.mono inter_subset_right,
        fun _ h => (eg ⟨⟨h.1,h.2.1⟩,h.2.2⟩).symm⟩)
  exact ⟨F,hF,e x rfl⟩

theorem Straight.retract (s : Straight X A T x) (ax : A ⊆ X) (tx : T ⊆ X) :
    ∃ ρ : V → V, ContDiff ℝ ∞ ρ ∧ ρ =ᶠ[𝓝[T] x] id ∧
      ∀ᶠ y in 𝓝[A] x, ρ y ∈ T ∩ A := by
  obtain ⟨f,d,a,t,_⟩ := s
  obtain ⟨F,hF,e⟩ := smooth_near d
  obtain ⟨l,k,lf⟩ := inverse_germ d
  obtain ⟨L,hL,b⟩ := smooth_near k
  have p : plane 2 ⊆ plane 4 := fun _ hz i hi => hz i (by omega)
  have h : half 4 ⊆ plane 4 := fun _ hz => hz.1
  have m := ((inverse_near t (lf.filter_mono (nhdsWithin_mono x tx))).1).congr
    (b.filter_mono (nhdsWithin_mono _ p))
  have n := ((inverse_near a (lf.filter_mono (nhdsWithin_mono x ax))).1).congr
    (b.filter_mono (nhdsWithin_mono _ h))
  let u := selectPlane 2 ∘ F
  have hu : ContDiff ℝ ∞ u := (selectPlane_smooth 2).comp hF
  have e₀ : u x = f x := by
    rw [show u x = selectPlane 2 (F x) from rfl,
      mem_of_mem_nhdsWithin d.mem.1 e,selectPlane_eq t.mem.2]
  have ty : Tendsto u (𝓝[A] x) (𝓝 (f x)) := by
    rw [← e₀]
    exact hu.continuous.continuousWithinAt
  have m' : Tendsto u (𝓝[A] x) (𝓝[plane 2] (f x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ty,Eventually.of_forall fun _ => selectPlane_mem _ _⟩
  have n' : Tendsto u (𝓝[A] x) (𝓝[half 4] (f x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ty,?_⟩
    filter_upwards [(a.congr (e.filter_mono (nhdsWithin_mono _ ax))).tendsto
      self_mem_nhdsWithin] with y hy using ⟨p (selectPlane_mem _ _),hy.2⟩
  refine ⟨L ∘ u,hL.comp hu,?_,?_⟩
  · have z : ∀ᶠ y in 𝓝[X] x, L (f y) = y := by
      filter_upwards [d.tendsto.eventually b,lf] with y hy k using hy.trans k
    filter_upwards [z.filter_mono (nhdsWithin_mono x tx),t.tendsto self_mem_nhdsWithin,
      e.filter_mono (nhdsWithin_mono x tx)] with y hy ky eq
    change L (selectPlane 2 (F y)) = y
    rw [eq,selectPlane_eq ky,hy]
  · filter_upwards [(m.tendsto.comp m') self_mem_nhdsWithin,
      (n.tendsto.comp n') self_mem_nhdsWithin] with y hy ky using ⟨hy,ky⟩

end Brunnian.Pairs
