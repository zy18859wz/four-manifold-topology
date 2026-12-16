module

public import Brunnian.StandardSphere.Diff
public import Brunnian.StandardSphere.Immersion

/-!
# Equivalence of the two smooth embedding tests on round spheres

The local inverse of an immersion supplies smooth extensions on the
image of an embedding. Conversely the smooth inverse on the image
provides the local left inverses used to construct immersion charts.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardSphere
open Appendix Set Function Topology Filter Manifold
open scoped ContDiff Manifold

variable {n m : ℕ} {a b : V → V} {f : S n → S m}

theorem smooth_inverse_germs (hf : IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ f)
    (hb : ∀ x, b (point (f x)) = point x) : GermSmooth b (range f) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨U,ho,hu,g,hg,hl⟩ := Normal.inverse_germ hf.isImmersion x
  obtain ⟨W,hw,ow,xw⟩ := mem_nhds_iff.mp hl
  obtain ⟨V,ov,ev⟩ := hf.isEmbedding.isInducing.isOpen_iff.mp ow
  refine ⟨U ∩ V,ho.inter ov,⟨hu,ev.ge xw⟩,point ∘ g,
    (point_smooth n).comp_contMDiffOn (hg.mono inter_subset_left),?_⟩
  rintro _ ⟨⟨y,rfl⟩,_,hy⟩
  rw [comp_apply,comp_apply,hb,show g (f y) = y from hw (ev.le hy)]

theorem realize_emb (hn : n < 10) (hm : m < 10)
    (h : ∀ x, a (point x) = point (f x)) (hf : IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ f) :
    IsEmb a (sphere n) (sphere m) := by
  have inj : InjOn a (sphere n) := by
    intro x hx y hy eq
    obtain ⟨u,rfl⟩ := (full hn).ge hx
    obtain ⟨v,rfl⟩ := (full hn).ge hy
    rw [h,h] at eq
    exact congrArg point (hf.isEmbedding.injective (point_inj hm eq))
  let b := invFunOn a (sphere n)
  have hl : LeftInvOn b a (sphere n) := inj.leftInvOn_invFunOn
  refine ⟨maps hn hm h,(smooth_iff hn hm h).mp hf.contMDiff,b,hl,?_⟩
  rw [range_eq hn h,← germs_iff hm]
  apply smooth_inverse_germs hf
  intro x
  rw [← h,hl (point_mem hn x)]

theorem left_inverse_at (hn : n < 10) (hc : Continuous f)
    (hb : ∀ x, b (point (f x)) = point x) (h : GermSmooth b (range f)) (x : S n) :
    ∃ g, ContMDiffAt (𝓡 m) (𝓡 n) ∞ g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id := by
  obtain ⟨V,ho,hx,k,hk,ek⟩ := h _ (mem_range_self x)
  have key (y : S n) (hy : f y ∈ V) : k (f y) = point y :=
    (ek ⟨mem_range_self y,hy⟩).symm.trans (hb y)
  have hx' : k (f x) ∈ radialDomain hn := by
    rw [key x hx]
    exact point_radial hn _
  refine ⟨radial hn x ∘ k,?_,?_⟩
  · exact ((radial_smooth hn x).contMDiffAt ((radial_open hn).mem_nhds hx')).comp _
      (hk.contMDiffAt (ho.mem_nhds hx))
  · filter_upwards [(ho.preimage hc).mem_nhds hx] with y hy
    rw [comp_apply,comp_apply,key y hy,radial_point,id_eq]

theorem recover_emb (hn : n < 10) (hm : m < 10)
    (h : ∀ x, a (point x) = point (f x)) (ha : IsEmb a (sphere n) (sphere m)) :
    IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ f := by
  have hf := (smooth_iff hn hm h).mpr ha.smooth
  have inj : Injective f := by
    intro x y e
    apply point_inj hn
    apply ha.inj (point_mem hn x) (point_mem hn y)
    rw [h,h,e]
  obtain ⟨b,hb,bs⟩ := ha.inverse
  rw [range_eq hn h,← germs_iff hm] at bs
  have he (x : S n) : b (point (f x)) = point x := by
    rw [← h,hb (point_mem hn x)]
  exact ⟨Normal.immersion hf (left_inverse_at hn hf.continuous he bs),
    (hf.continuous.isClosedEmbedding inj).isEmbedding⟩

theorem emb_iff (hn : n < 10) (hm : m < 10) (h : ∀ x, a (point x) = point (f x)) :
    IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ f ↔ IsEmb a (sphere n) (sphere m) :=
  ⟨realize_emb hn hm h,recover_emb hn hm h⟩

theorem embedding_iff (hn : n < 10) (hm : m < 10) :
    IsEmb a (sphere n) (sphere m) ↔
      ∃ f : S n → S m, IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ f ∧
        ∀ x, a (point x) = point (f x) := by
  constructor
  · intro ha
    obtain ⟨f,h⟩ := recover_map hn hm ha.maps
    exact ⟨f,recover_emb hn hm h ha,h⟩
  · rintro ⟨f,hf,h⟩
    exact realize_emb hn hm h hf

end Brunnian.StandardSphere
