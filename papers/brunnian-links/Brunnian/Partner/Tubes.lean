module

public import Brunnian.Partner.Basic

/-!
# Moving a solid tube

Only the image is prescribed. No normal framing is transported as a
specified framing. The maps on fundamental groups are induced by the
actual embeddings of the handle.
-/

@[expose] public section
noncomputable section

namespace Brunnian

open Set Function

/-- Classical facts. The product retracts to its core circle. Freely
homotopic circles in the interior of a smooth four-manifold are ambiently
isotopic there by relative general position and isotopy extension.
Tubular neighborhood uniqueness gives equality of the images of tubes. -/
structure TubeIsotopy : Prop where
  core : ∀ {H : Four}, H.pts = handle →
    ∃ (C : Body 1) (a : Emb C H) (_ : Zed ≃* C.π),
      C.pts = sphere 1 ∧ a.f = id ∧ Bijective a.π
  move : ∀ {X : Four} {u v : V → V} {x : X.π}, IsEmb u handle (int4 X.pts) →
    IsEmb v handle (int4 X.pts) → Represents X u x → Represents X v x →
    ∃ g, IsDiff g X.pts X.pts ∧ EqOn g id (bd4 X.pts) ∧
      g '' (u '' handle) = v '' handle

/-- The basis choice for the second circle is changed so that the same
element of the ambient fundamental group is represented. -/
theorem move_handle (tube : TubeIsotopy) {H X : Four} (model : H.pts = handle)
    (i j : Emb H X) (hi : MapsTo i.f H.pts (int4 X.pts))
    (hj : MapsTo j.f H.pts (int4 X.pts)) (bi : Bijective i.π) (bj : Bijective j.π) :
    ∃ g, IsDiff g X.pts X.pts ∧ EqOn g id (bd4 X.pts) ∧
      g '' (i.f '' H.pts) = j.f '' H.pts := by
  obtain ⟨C, a, e, hc, ha, ba⟩ := tube.core model
  let ei := (i.comp a).equiv (bi.comp ba)
  let ej := (j.comp a).equiv (bj.comp ba)
  let x := ei (e zGen)
  have ri : Represents X i.f x :=
    ⟨C, i.comp a, e, hc, by change i.f ∘ a.f = _; rw [ha, comp_id], rfl⟩
  have rj : Represents X j.f x :=
    ⟨C, j.comp a, (e.trans ei).trans ej.symm, hc,
      by change j.f ∘ a.f = _; rw [ha, comp_id], ej.apply_symm_apply x⟩
  have ui : IsEmb i.f handle (int4 X.pts) := model ▸ i.emb.restrict Subset.rfl hi
  have uj : IsEmb j.f handle (int4 X.pts) := model ▸ j.emb.restrict Subset.rfl hj
  rw [model]
  exact tube.move ui uj ri rj

end Brunnian

