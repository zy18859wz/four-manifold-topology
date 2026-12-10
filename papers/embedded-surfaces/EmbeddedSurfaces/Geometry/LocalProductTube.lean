import EmbeddedSurfaces.Geometry.TubularExterior
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Uniformize local normal disk coordinates along a compact embedded core. -/
noncomputable section
open Set Function Topology Filter
namespace EmbeddedSurfaces.Geometry.ProductTube
variable {S X : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
  [TopologicalSpace X] [T2Space X]
variable (f : S → X) (F : S × ℂ → X) (hf : Injective f)
  (zeroF : ∀ s, F (s,0) = f s)
  (loc : IsLocalHomeomorphOn F (univ ×ˢ ({0} : Set ℂ)))

private def good : Set (S × ℂ) := {x | ∃ e : OpenPartialHomeomorph (S × ℂ) X, x ∈ e.source ∧ F=e}

include hf zeroF loc in
theorem local_width : ∃ r : ℝ, 0<r ∧ InjOn F (univ ×ˢ Metric.ball 0 r) ∧
    IsLocalHomeomorphOn F (univ ×ˢ Metric.ball 0 r) := by
  have ho : IsOpen (good F) := by
    apply isOpen_iff_mem_nhds.mpr; rintro x ⟨e,hx,he⟩
    exact mem_of_superset (e.open_source.mem_nhds hx) (fun _ h => ⟨e,h,he⟩)
  let K := (univ : Set S) ×ˢ ({0} : Set ℂ)
  have hi : InjOn F K := by
    rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,u⟩ ⟨_,hu⟩ h
    change t=0 at ht; change u=0 at hu
    subst t; subst u; rw [zeroF,zeroF] at h; exact Prod.ext (hf h) rfl
  obtain ⟨N,hN,hK,hI⟩ := hi.exists_isOpen_superset (isCompact_univ.prod isCompact_singleton)
    (fun _ hx => loc.continuousAt hx) (by
      intro x hx; obtain ⟨e,he,eq⟩ := loc x hx
      exact ⟨e.source,e.open_source.mem_nhds he,eq ▸ e.injOn⟩)
  obtain ⟨A,W,_,hW,hA,h0,sub⟩ := generalized_tube_lemma (isCompact_univ (X := S))
    (isCompact_singleton (x := (0:ℂ))) (hN.inter ho) (show K ⊆ N ∩ good F from fun x hx => ⟨hK hx,loc x hx⟩)
  obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp hW 0 (h0 (mem_singleton _))
  have small : (univ : Set S) ×ˢ Metric.ball 0 r ⊆ N ∩ good F := (prod_mono hA ball).trans sub
  exact ⟨r,hr,hI.mono (small.trans inter_subset_left),fun x hx => (small hx).2⟩

def localRadius := (local_width f F hf zeroF loc).choose
theorem localRadius_pos : 0 < localRadius f F hf zeroF loc := (local_width f F hf zeroF loc).choose_spec.1

def ofLocal : ProductTube f := by
  let r := localRadius f F hf zeroF loc
  have h := (local_width f F hf zeroF loc).choose_spec
  let e := (OpenPartialHomeomorph.refl S).prod (OpenPartialHomeomorph.univBall (0:ℂ) r)
  have es : e.source=univ := by simp [e]
  have et : e.target=univ ×ˢ Metric.ball 0 r := by simp [e,OpenPartialHomeomorph.univBall_target _ (localRadius_pos f F hf zeroF loc),r]
  have emb := e.isOpenEmbedding es
  have maps (x : S × ℂ) : e x ∈ univ ×ˢ Metric.ball 0 r := et ▸ e.map_source (es ▸ mem_univ x)
  have he : IsOpenEmbedding (F ∘ e) := IsLocalHomeomorph.isOpenEmbedding_of_injective
    (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr (h.2.2.comp emb.isLocalHomeomorph.isLocalHomeomorphOn
      (fun x _ => maps x))) (fun x y he => emb.injective (h.2.1 (maps x) (maps y) he))
  refine ⟨he.toOpenPartialHomeomorph _,by simp,fun x => ?_⟩
  change F (x,OpenPartialHomeomorph.univBall (0:ℂ) r 0) = f x
  rw [OpenPartialHomeomorph.univBall_apply_zero,zeroF]

theorem ofLocal_apply (x : S) (z : ℂ) : (ofLocal f F hf zeroF loc).chart (x,z) =
    F (x,OpenPartialHomeomorph.univBall (0:ℂ) (localRadius f F hf zeroF loc) z) := rfl
end EmbeddedSurfaces.Geometry.ProductTube
