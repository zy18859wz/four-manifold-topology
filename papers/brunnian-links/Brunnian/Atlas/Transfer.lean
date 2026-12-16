module

public import Brunnian.Atlas.Smooth

/-!
# Embeddings and diffeomorphisms in any realization

Both directions are needed. An ambient map passing the embedded test
determines a smooth map in charts, even when its inverse has been given
arbitrary values away from its image. In particular two realizations
are diffeomorphic by the map preserving each abstract point.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function Topology TopologicalSpace

namespace Realization
variable {n m : ℕ} {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas n E} {B : Atlas m F} (P : Realization A) (Q : Realization B)
    {s : Set E} {t : Set F} {f : E → F} {a : V → V}

theorem emb_iff (h : ∀ x ∈ s, a (P.point x) = Q.point (f x)) :
    A.Embedding B f s t ↔ IsEmb a (P.point '' s) (Q.point '' t) := by
  constructor
  · intro he
    obtain ⟨g,hg,gs⟩ := he.inverse
    refine ⟨?_,(P.smooth_iff Q h).mp he.smooth,Q.express P g,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      rw [h x hx]
      exact mem_image_of_mem _ (he.maps hx)
    · rintro _ ⟨x,hx,rfl⟩
      rw [h x hx,express_apply,hg hx]
    · rw [P.image_eq Q h]
      exact Q.smooth_express P (fun _ _ => express_apply _ _ _ _) gs
  · intro he
    obtain ⟨b,hb,bs⟩ := he.inverse
    have hj : InjOn f s := by
      intro x hx y hy eq
      apply P.inj
      apply he.inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      rw [h x hx,h y hy,eq]
    let _ : Nonempty E := ⟨P.identify P.body.base⟩
    have li := hj.leftInvOn_invFunOn
    refine ⟨?_,P.smooth_of_express Q h he.smooth,invFunOn f s,li,?_⟩
    · intro x hx
      apply Q.mem_image.mp
      rw [← h x hx]
      exact he.maps (mem_image_of_mem _ hx)
    · rw [P.image_eq Q h] at bs
      refine Q.smooth_of_express P ?_ bs
      rintro _ ⟨x,hx,rfl⟩
      rw [li hx,← h x hx,hb (mem_image_of_mem _ hx)]

theorem diff_iff (h : ∀ x ∈ s, a (P.point x) = Q.point (f x)) :
    A.Diffeomorphism B f s t ↔ IsDiff a (P.point '' s) (Q.point '' t) := by
  constructor
  · intro hd
    refine ⟨(P.emb_iff Q h).mp hd.toEmbedding,?_⟩
    change Q.point '' t ⊆ a '' (P.point '' s)
    rw [P.image_eq Q h]
    exact image_mono hd.onto
  · intro hd
    refine ⟨(P.emb_iff Q h).mpr hd.toIsEmb,fun y hy => ?_⟩
    apply Q.mem_image.mp
    rw [← P.image_eq Q h]
    exact hd.onto (mem_image_of_mem _ hy)

variable (R : Realization A)

/-- Identity in the abstract atlas, with the prescribed map on the
whole realized manifold. This applies simultaneously to all markings. -/
theorem change : IsDiff (P.express R id) P.body.pts R.body.pts := by
  rw [← P.full,← R.full]
  exact (P.diff_iff R (fun _ _ => P.express_apply R id _)).mp (A.diff_id univ)

theorem change_on (d : Set E) : IsDiff (P.express R id) (P.point '' d) (R.point '' d) :=
  (P.diff_iff R (fun _ _ => P.express_apply R id _)).mp (A.diff_id d)

theorem change_image (d : Set E) :
    P.express R id '' (P.point '' d) = R.point '' d :=
  (P.change_on R d).image

theorem same : Diffeomorphic P.body.pts R.body.pts := ⟨_,P.change R⟩

theorem compare (s : Set E) (t : Set F) :
    (∃ f, A.Diffeomorphism B f s t) ↔ Diffeomorphic (P.point '' s) (Q.point '' t) := by
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨P.express Q g,(P.diff_iff Q (fun _ _ => express_apply _ _ _ _)).mp hg⟩
  · rintro ⟨b,hb⟩
    let _ : Nonempty F := ⟨Q.identify Q.body.base⟩
    refine ⟨invFun Q.point ∘ b ∘ P.point,(P.diff_iff Q ?_).mpr hb⟩
    intro x hx
    obtain ⟨y,_,hy⟩ := hb.maps (mem_image_of_mem _ hx)
    rw [comp_apply,comp_apply,← hy,leftInverse_invFun Q.inj y]

end Realization
end Brunnian.Classifying
