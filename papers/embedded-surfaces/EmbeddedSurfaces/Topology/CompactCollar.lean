import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! A local collar along a compact slice restricts to a uniformly wide
embedded collar. The affine width is then parametrized by the whole line. -/
noncomputable section
namespace EmbeddedSurfaces.CompactCollar
open Set Topology Filter Function
variable {S B : Type*} [TopologicalSpace S] [TopologicalSpace B] [CompactSpace S] [T2Space B]

private def good (f : S × ℝ → B) := {x | ∃ e : OpenPartialHomeomorph (S × ℝ) B, x ∈ e.source ∧ f = e}

private theorem open_good (f : S × ℝ → B) : IsOpen (good f) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨e,hx,he⟩
  exact mem_of_superset (e.open_source.mem_nhds hx) (fun _ h => ⟨e,h,he⟩)

theorem width {f : S × ℝ → B} (core : Injective fun s => f (s,0))
    (localChart : IsLocalHomeomorphOn f (univ ×ˢ ({0} : Set ℝ))) :
    ∃ r : ℝ, 0 < r ∧ InjOn f (univ ×ˢ Metric.ball 0 r) ∧
      IsLocalHomeomorphOn f (univ ×ˢ Metric.ball 0 r) := by
  let K := (univ : Set S) ×ˢ ({0} : Set ℝ)
  have inj : InjOn f K := by
    rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,u⟩ ⟨_,hu⟩ h
    change t = 0 at ht; change u = 0 at hu
    subst t; subst u; exact Prod.ext (core h) rfl
  obtain ⟨N,hN,hK,hI⟩ := inj.exists_isOpen_superset (isCompact_univ.prod isCompact_singleton)
    (fun _ hx => localChart.continuousAt hx) (by
      intro x hx; obtain ⟨e,he,eq⟩ := localChart x hx
      exact ⟨e.source,e.open_source.mem_nhds he,eq ▸ e.injOn⟩)
  obtain ⟨A,W,_,hW,hA,h0,sub⟩ := generalized_tube_lemma (isCompact_univ (X := S))
    (isCompact_singleton (x := (0:ℝ))) (hN.inter (open_good f)) (show K ⊆ N ∩ good f from fun x hx => ⟨hK hx,localChart x hx⟩)
  obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp hW 0 (h0 (mem_singleton _))
  have small : (univ : Set S) ×ˢ Metric.ball 0 r ⊆ N ∩ good f :=
    (prod_mono hA ball).trans sub
  exact ⟨r,hr,hI.mono (small.trans inter_subset_left),fun x hx => (small hx).2⟩

def compress (r : ℝ) : OpenPartialHomeomorph (S × ℝ) (S × ℝ) :=
  (OpenPartialHomeomorph.refl S).prod (OpenPartialHomeomorph.univBall (0:ℝ) r)

theorem embedding {f : S × ℝ → B} {r : ℝ} (hr : 0 < r) (inj : InjOn f (univ ×ˢ Metric.ball 0 r))
    (hc : IsLocalHomeomorphOn f (univ ×ˢ Metric.ball 0 r)) :
    IsOpenEmbedding (f ∘ compress (S := S) r) := by
  let e := compress (S := S) r
  have es : e.source = univ := by simp [e,compress]
  have et : e.target = univ ×ˢ Metric.ball 0 r := by simp [e,compress,OpenPartialHomeomorph.univBall_target _ hr]
  have emb := e.isOpenEmbedding es
  have maps (x : S × ℝ) : e x ∈ univ ×ˢ Metric.ball 0 r := et ▸ e.map_source (es ▸ mem_univ x)
  apply IsLocalHomeomorph.isOpenEmbedding_of_injective
  · exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr (hc.comp emb.isLocalHomeomorph.isLocalHomeomorphOn (fun x _ => maps x))
  · exact fun x y he => emb.injective (inj (maps x) (maps y) he)

end EmbeddedSurfaces.CompactCollar
