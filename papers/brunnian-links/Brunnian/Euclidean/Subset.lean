module

public import Brunnian.Euclidean.Embedding
public import Brunnian.Euclidean.Table
public import Brunnian.Euclidean.Recovery

/-!
# Restriction along smooth embeddings of open link complements

The ambient links can have different component counts. The map is only
given on the open complements. There are no prescribed tubular ends.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Appendix Classifying Library Manifold
open scoped Manifold ContDiff

variable {m n : ℕ} {L : Link 2 m} {B : Link 2 n}
    {D : LinkData (Fin m)} {U : LinkData (Fin n)}

namespace Appendix.Link

theorem charts_emb_iff (e : L.coordinates = D.L) (u : B.coordinates = U.L)
    (f : L.domain → B.domain) :
    L.charts.Embedding B.charts f univ univ ↔ IsSmoothEmbedding (𝓡 4) (𝓡 4) ∞ f := by
  let p := L.modelOf D e
  let q := B.modelOf U u
  have h := (chartModel e).emb_iff (chartModel u) (f := f) (s := univ) (t := univ)
    (a := p.express q f) (fun x _ => p.express_apply q f x)
  rw [Classifying.Realization.full,Classifying.Realization.full] at h
  exact h.trans (p.embedding_iff q (p.express_apply q f)).symm

theorem charts_oriented (e : L.coordinates = D.L) : L.charts.Orientable :=
  (chartModel e).orientable_iff.mpr D.complement_orientable

theorem equivalent_of_diff (e : L.coordinates = D.L) (u : B.coordinates = U.L)
    (W : Whitney) (H : FirstHurewicz) (f : L.domain ≃ₘ⟮𝓡 4,𝓡 4⟯ B.domain) :
    L.EquivalentTables B := by
  let g : L.Complement ≃ₜ B.Complement := f.toHomeomorph
  let F : C(L.Complement,B.Complement) := ⟨g,g.continuous⟩
  let q := singularEquiv g
  have ht : singularPush F L.cyclic = B.cyclic := cyclic_invariant e u W H f
  refine ⟨q,fun v d => ?_⟩
  rw [← ht]
  constructor
  · intro h
    refine ⟨(_,d),h,Prod.ext ?_ rfl⟩
    change q '' (Integral.signed v) = Integral.signed (q v)
    simp [Integral.signed]
  · rintro ⟨⟨s,k⟩,hs,h⟩
    change (q '' s,k) = (Integral.signed (q v),d) at h
    obtain ⟨he,rfl⟩ := Prod.mk.inj h
    have eq : s = Integral.signed v :=
      Set.image_injective.mpr q.injective (he.trans (by simp [Integral.signed]))
    exact eq ▸ hs

end Appendix.Link

namespace Paper

theorem lemma_4_3_mathlib (t : Surfaces) (r : SmoothReplacement)
    (p : Restriction) (H : FirstHurewicz)
    {f : L.domain → B.domain} (hf : IsSmoothEmbedding (𝓡 4) (𝓡 4) ∞ f)
    (x : L.Complement)
    (h : Bijective (FundamentalGroup.map (⟨f,hf.contMDiff.continuous⟩ :
      C(L.Complement,B.Complement)) x)) :
    let F : C(L.Complement,B.Complement) := ⟨f,hf.contMDiff.continuous⟩
    Bijective (singularMap F) ∧ B.cyclic ⊆ singularPush F L.cyclic := by
  obtain ⟨D,e⟩ := L.realize_coordinates t r
  obtain ⟨U,u⟩ := B.realize_coordinates t r
  let P := Link.chartModel e
  let Q := Link.chartModel u
  have k := (Link.charts_emb_iff e u f).mpr hf
  exact ⟨P.singular_bijective Q H _ k h,
    P.singular_restrict Q H p _ k h (Link.charts_oriented e)⟩

end Paper
end Brunnian
