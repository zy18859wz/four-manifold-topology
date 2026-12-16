module

public import Brunnian.Geometry.Smooth
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Smooth realizations with local retractions

Compare a Mathlib manifold with a subset of the fixed Euclidean space.
A smooth local retraction at each point suffices, so the construction
works on arbitrary open subsets and needs no uniform tubular radius.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Euclidean
open Function Set Topology Filter TopologicalSpace Manifold
open scoped ContDiff Manifold

variable {G H F J : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace J]

structure Realization (I : ModelWithCorners ℝ G H)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] (W : Region) where
  c : M → V
  emb : IsEmbedding c
  image : range c = W
  smooth : ContMDiff I 𝓘(ℝ, V) ∞ c
  retract : ∀ x, ∃ U : Region, IsOpen U ∧ c x ∈ U ∧
    ∃ r : V → M, ContMDiffOn 𝓘(ℝ, V) I ∞ r U ∧ ∀ y, c y ∈ U → r (c y) = y

namespace Realization

variable {I : ModelWithCorners ℝ G H} {K : ModelWithCorners ℝ F J}
    {M N : Type} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace J N] {W T : Region} (p : Realization I M W)

theorem mem (x : M) : p.c x ∈ W := p.image.le (mem_range_self x)
theorem onto {z : V} (hz : z ∈ W) : ∃ x, p.c x = z := p.image.ge hz

def homeo : M ≃ₜ W :=
  p.emb.toHomeomorph.trans (Homeomorph.setCongr p.image)

theorem homeo_val (x : M) : (p.homeo x).val = p.c x := rfl

theorem smooth_from_iff {a : V → V} :
    ContMDiff I 𝓘(ℝ,V) ∞ (a ∘ p.c) ↔ SmoothOn a W := by
  constructor
  · intro h z hz
    obtain ⟨x,rfl⟩ := p.onto hz
    obtain ⟨U,u,hx,r,hr,l⟩ := p.retract x
    refine ⟨U,u,hx,(a ∘ p.c) ∘ r,(h.comp_contMDiffOn hr).contDiffOn,?_⟩
    intro y hy
    obtain ⟨b,rfl⟩ := p.onto hy.1
    rw [comp_apply,comp_apply,l _ hy.2]
  · intro h x
    obtain ⟨U,u,z,f,hf,e⟩ := h _ (p.mem x)
    apply ((hf.contMDiffOn.contMDiffAt (u.mem_nhds z)).comp x (p.smooth x)).congr_of_eventuallyEq
    filter_upwards [p.emb.continuous.continuousAt.eventually (u.eventually_mem z)] with y hy
    exact e ⟨p.mem y,hy⟩

theorem smooth_into_iff {f : N → M} :
    ContMDiff K I ∞ f ↔ ContMDiff K 𝓘(ℝ,V) ∞ (p.c ∘ f) := by
  refine ⟨fun h => p.smooth.comp h,fun h x => ?_⟩
  obtain ⟨U,u,hx,r,hr,l⟩ := p.retract (f x)
  apply ((hr.contMDiffAt (u.mem_nhds hx)).comp x (h x)).congr_of_eventuallyEq
  filter_upwards [h.continuous.continuousAt.eventually (u.eventually_mem
    (show (p.c ∘ f) x ∈ U from hx))] with y hy
  exact (l (f y) hy).symm

def restrict (U : Opens M) : Realization I U (p.c '' (U : Set M)) where
  c := p.c ∘ Subtype.val
  emb := p.emb.comp IsEmbedding.subtypeVal
  image := by rw [range_comp,Subtype.range_coe]
  smooth := p.smooth.comp contMDiff_subtype_val
  retract := by
    classical
    intro x
    obtain ⟨A,u,hx,r,hr,l⟩ := p.retract x.val
    let g (z : V) : U := if h : r z ∈ U then ⟨r z,h⟩ else x
    have t : r (p.c x.val) ∈ U := (l _ hx).symm ▸ x.property
    refine ⟨A ∩ r ⁻¹' (U : Set M),hr.continuousOn.isOpen_inter_preimage u U.isOpen,
      ⟨hx,t⟩,g,?_,?_⟩
    · intro z hz
      apply (ContMDiffWithinAt.subtypeVal_comp_iff U g _ _).mp
      have k : ContMDiffOn 𝓘(ℝ,V) I ∞ r (A ∩ r ⁻¹' (U : Set M)) :=
        hr.mono inter_subset_left
      have eq : EqOn (Subtype.val ∘ g) r (A ∩ r ⁻¹' (U : Set M)) := by
        intro y hy
        dsimp only [g,comp_apply]
        rw [dite_eq_left (show r y ∈ U from hy.2)]
      exact k.congr eq z hz
    · intro y hy
      apply Subtype.ext
      change (g (p.c y.val)).val = y.val
      unfold g
      rw [dite_eq_left (show r (p.c y.val) ∈ U from hy.2)]
      exact l _ hy.1

end Realization
end Brunnian.Euclidean
