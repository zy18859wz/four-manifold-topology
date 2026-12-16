module

public import Brunnian.Euclidean.Transfer
public import Brunnian.StandardSphere.Embedding

/-!
# Smooth embeddings on noncompact manifolds

For arbitrary Euclidean realizations of manifolds without boundary,
Mathlib's immersion and topological embedding conditions are equivalent
to having a smooth inverse on the image in ambient coordinates. No
properness or compactness of the embedding is needed.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Euclidean.Realization
open Set Function Topology Filter Manifold StandardSphere.Normal
open scoped Manifold ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N]
    {W T : Region} (p : Realization 𝓘(ℝ,E) M W) (q : Realization 𝓘(ℝ,F) N T)
    {f : M → N} {a b : V → V}

theorem embedded (h : ∀ x, a (p.c x) = q.c (f x)) (ha : IsEmb a W T) :
    IsEmbedding f := by
  have v : IsEmbedding (a ∘ p.c) :=
    IsEmbedding.subtypeVal.comp (ha.onto_image.homeo.isEmbedding.comp p.homeo.isEmbedding)
  rw [show a ∘ p.c = q.c ∘ f from funext h] at v
  exact q.emb.of_comp_iff.mp v

theorem inverse_extension (h : ∀ x, a (p.c x) = q.c (f x))
    (hb : LeftInvOn b a W) (hf : IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) :
    SmoothOn b (a '' W) := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,rfl⟩ := p.onto hz
  obtain ⟨U,ho,hu,g,hg,hl⟩ := inverse_germ hf.isImmersion x
  obtain ⟨S,hs,os,xs⟩ := mem_nhds_iff.mp hl
  obtain ⟨R,oR,eR⟩ := hf.isEmbedding.isInducing.isOpen_iff.mp os
  obtain ⟨A,oA,ha,r,hr,kr⟩ := q.retract (f x)
  have op := hr.continuousOn.isOpen_inter_preimage oA (ho.inter oR)
  have hr' : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,F) ∞ r (A ∩ r ⁻¹' (U ∩ R)) :=
    hr.mono inter_subset_left
  have m : MapsTo r (A ∩ r ⁻¹' (U ∩ R)) U := fun _ k => k.2.1
  refine ⟨_,op,?_,p.c ∘ g ∘ r,(p.smooth.comp_contMDiffOn (hg.comp hr' m)).contDiffOn,?_⟩
  · rw [h]
    refine ⟨ha,?_⟩
    rw [mem_preimage,kr _ ha]
    exact ⟨hu,eR.ge xs⟩
  · rintro _ ⟨⟨w,hw,rfl⟩,ha',hr'⟩
    obtain ⟨y,rfl⟩ := p.onto hw
    rw [h] at ha' hr'
    rw [mem_preimage,kr _ ha'] at hr'
    rw [hb hw,h,comp_apply,comp_apply,kr _ ha',show g (f y) = y from hs (eR.le hr'.2)]

theorem realize_embedding (h : ∀ x, a (p.c x) = q.c (f x))
    (hf : IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) : IsEmb a W T := by
  have inj : InjOn a W := by
    intro x hx y hy eq
    obtain ⟨u,rfl⟩ := p.onto hx
    obtain ⟨v,rfl⟩ := p.onto hy
    rw [h,h] at eq
    exact congrArg p.c (hf.isEmbedding.injective (q.emb.injective eq))
  exact ⟨p.maps q h,(p.smooth_iff q h).mp hf.contMDiff,invFunOn a W,
    inj.leftInvOn_invFunOn,p.inverse_extension q h inj.leftInvOn_invFunOn hf⟩

theorem inverse_at (h : ∀ x, a (p.c x) = q.c (f x)) (ha : IsEmb a W T) (x : M) :
    ∃ g, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id := by
  obtain ⟨b,hl,hb⟩ := ha.inverse
  obtain ⟨U,oU,hx,k,hk,ek⟩ := hb _ (mem_image_of_mem _ (p.mem x))
  obtain ⟨A,oA,ha',r,hr,kr⟩ := p.retract x
  rw [h] at hx
  have eq (y : M) (hy : q.c (f y) ∈ U) : k (q.c (f y)) = p.c y := by
    rw [← h] at hy ⊢
    exact (ek ⟨mem_image_of_mem _ (p.mem y),hy⟩).symm.trans (hl (p.mem y))
  refine ⟨r ∘ k ∘ q.c,?_,?_⟩
  · have hA : (k ∘ q.c) (f x) ∈ A := by rw [comp_apply,eq _ hx]; exact ha'
    exact (hr.contMDiffAt (oA.mem_nhds hA)).comp _
      ((hk.contMDiffOn.contMDiffAt (oU.mem_nhds hx)).comp _ (q.smooth _))
  · have c := q.emb.continuous.comp (p.embedded q h ha).continuous
    filter_upwards [(oU.preimage c).mem_nhds hx,(oA.preimage p.emb.continuous).mem_nhds ha']
      with y hy hy'
    rw [comp_apply,comp_apply,comp_apply,eq y hy,kr _ hy',id_eq]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

theorem embedding_iff (h : ∀ x, a (p.c x) = q.c (f x)) :
    IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f ↔ IsEmb a W T :=
  ⟨p.realize_embedding q h,fun ha =>
    ⟨immersion ((p.smooth_iff q h).mpr ha.smooth) (p.inverse_at q h ha),
      p.embedded q h ha⟩⟩

end Brunnian.Euclidean.Realization
