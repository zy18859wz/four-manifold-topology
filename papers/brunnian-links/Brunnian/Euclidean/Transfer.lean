module

public import Brunnian.Euclidean.Realization

/-!
# Diffeomorphisms in smooth Euclidean realizations

The map on either model is retained pointwise. Surjectivity and the
inverse identities are transported by the coordinate embeddings,
independently of any choices of extension off the embedded submanifold.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Euclidean.Realization
open Function Set Topology Manifold
open scoped ContDiff Manifold

variable {G H F J : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace J]
    {I : ModelWithCorners ℝ G H} {K : ModelWithCorners ℝ F J}
    {M N : Type} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace J N] {W T : Region}
    (p : Realization I M W) (q : Realization K N T)
    {a b : V → V} {f : M → N} {g : N → M}

def express (f : M → N) : V → V := extend p.c (q.c ∘ f) id

theorem express_apply (f : M → N) (x : M) :
    p.express q f (p.c x) = q.c (f x) := p.emb.injective.extend_apply _ _ x

theorem recover (h : MapsTo a W T) :
    ∃ f : M → N, ∀ x, a (p.c x) = q.c (f x) := by
  choose f hf using fun x => q.onto (h (p.mem x))
  exact ⟨f,fun x => (hf x).symm⟩

theorem maps (h : ∀ x, a (p.c x) = q.c (f x)) : MapsTo a W T := by
  intro x hx
  obtain ⟨y,rfl⟩ := p.onto hx
  exact (h y).symm ▸ q.mem (f y)

theorem left (h : ∀ x, a (p.c x) = q.c (f x)) (k : ∀ y, b (q.c y) = p.c (g y)) :
    LeftInverse g f ↔ LeftInvOn b a W := by
  constructor
  · intro u z hz
    obtain ⟨x,rfl⟩ := p.onto hz
    rw [h,k,u x]
  · intro u x
    apply p.emb.injective
    rw [← k,← h,u (p.mem x)]

theorem smooth_iff (h : ∀ x, a (p.c x) = q.c (f x)) :
    ContMDiff I K ∞ f ↔ SmoothOn a W := by
  rw [q.smooth_into_iff,← p.smooth_from_iff,
    show a ∘ p.c = q.c ∘ f from funext h]

theorem realize_diff {e : M ≃ₘ⟮I,K⟯ N} (h : ∀ x, a (p.c x) = q.c (e x)) :
    IsDiff a W T := by
  have k := q.express_apply p e.symm
  have m := p.maps q h
  refine ⟨⟨m,(p.smooth_iff q h).mp e.contMDiff,q.express p e.symm,
    (p.left q h k).mp e.symm_apply_apply,
    ((q.smooth_iff p k).mp e.symm.contMDiff).mono m.image_subset⟩,?_⟩
  intro y hy
  obtain ⟨v,rfl⟩ := q.onto hy
  exact ⟨p.c (e.symm v),p.mem _,by rw [h,e.apply_symm_apply]⟩

theorem diff_iff : IsDiff a W T ↔
    ∃ e : M ≃ₘ⟮I,K⟯ N, ∀ x, a (p.c x) = q.c (e x) := by
  constructor
  · intro ha
    obtain ⟨b,hb,l,r⟩ := ha.inverse_exists
    obtain ⟨u,h⟩ := p.recover q ha.maps
    obtain ⟨v,k⟩ := q.recover p hb.maps
    exact ⟨⟨⟨u,v,(p.left q h k).mpr l,(q.left p k h).mpr r⟩,
      (p.smooth_iff q h).mpr ha.smooth,(q.smooth_iff p k).mpr hb.smooth⟩,h⟩
  · rintro ⟨e,h⟩
    exact p.realize_diff q h

include p q

theorem diffeomorphic_iff : Diffeomorphic W T ↔ Nonempty (M ≃ₘ⟮I,K⟯ N) := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨e,_⟩ := (p.diff_iff q).mp h
    exact ⟨e⟩
  · rintro ⟨e⟩
    exact ⟨_,p.realize_diff q (p.express_apply q e)⟩

theorem homeomorphic_iff : Homeomorphic W T ↔ Nonempty (M ≃ₜ N) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨p.homeo.trans (e.trans q.homeo.symm)⟩
  · rintro ⟨e⟩
    exact ⟨p.homeo.symm.trans (e.trans q.homeo)⟩

end Brunnian.Euclidean.Realization
