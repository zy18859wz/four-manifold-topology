module

public import Brunnian.Euclidean.OpenSphere
public import Brunnian.Atlas.Transfer
public import Brunnian.Partner.SphereBodies

/-!
# Smooth atlases on actual link complements

This atlas has one chart into the round sphere, with the entire open
complement as source. It needs no chosen tubes, no basepoint and no
existence hypothesis. Its notion of smooth map on the open complement
is precisely the one given by the Mathlib charts.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Topology Classifying Appendix StandardSphere
open scoped Manifold ContDiff

namespace Euclidean

def roundBody : Four where
  pts := sphere 4
  base := ⟨_,(SphericalCharts.path_sphere (n := 4) (by decide) (by decide)).nonempty.choose_spec⟩
  pc := isPathConnected_iff_pathConnectedSpace.mp
    (SphericalCharts.path_sphere (by decide) (by decide))
  manifold := SphericalCharts.of_inside (by decide) (by decide)
    (SphericalCharts.interior_sphere (by decide))

end Euclidean

namespace Appendix.Link
variable {m k : ℕ} {L : Link 2 m} {K : Link 2 k}
    {D : LinkData (Fin m)} {U : LinkData (Fin k)}

def sphereCoord (L : Link 2 m) : L.Complement → Euclidean.roundBody.pts :=
  (homeo (by decide : 4 < 10)) ∘ (Subtype.val : L.domain → S 4)

theorem open_sphereCoord (L : Link 2 m) : IsOpenEmbedding L.sphereCoord :=
  (homeo (by decide : 4 < 10)).isOpenEmbedding.comp L.domain.isOpen.isOpenEmbedding_subtypeVal

def charts (L : Link 2 m) : Atlas 4 L.Complement where
  model _ := Euclidean.roundBody
  chart i := by
    let _ : Nonempty L.Complement := ⟨i⟩
    exact L.open_sphereCoord.toOpenPartialHomeomorph _
  center _ := trivial
  transition _ _ := ⟨id,.id _,fun _ _ => rfl⟩

theorem charts_target (e : L.coordinates = D.L) (i : L.Complement) :
    Subtype.val '' (L.charts.chart i).target = D.O.pts := by
  change Subtype.val '' (L.sphereCoord '' univ) = _
  rw [← image_comp,image_univ]
  exact (L.modelOf D e).image

def chartModel (e : L.coordinates = D.L) : Classifying.Realization L.charts where
  body := D.O
  identify := (L.modelOf D e).homeo.symm
  compat := by
    intro i
    let h := (L.modelOf D e).homeo
    refine ⟨id,?_,fun z _ => ?_⟩
    · rw [charts_target e]
      change IsDiff id (Subtype.val '' (h.symm ⁻¹' univ)) D.O.pts
      rw [preimage_univ,image_univ,Subtype.range_val]
      exact .id _
    · exact congrArg Subtype.val (h.apply_symm_apply z).symm

theorem chartModel_point (e : L.coordinates = D.L) (x : L.Complement) :
    (chartModel e).point x = point x.val := rfl

theorem charts_smooth_iff (e : L.coordinates = D.L) (u : K.coordinates = U.L)
    (f : L.domain → K.domain) :
    L.charts.Smooth K.charts f univ ↔ ContMDiff (𝓡 4) (𝓡 4) ∞ f := by
  let p := L.modelOf D e
  let q := K.modelOf U u
  have h := (chartModel e).smooth_iff (chartModel u) (f := f) (s := univ)
    (a := p.express q f) (fun x _ => p.express_apply q f x)
  rw [Classifying.Realization.full] at h
  exact h.trans (p.smooth_iff q (p.express_apply q f)).symm

theorem charts_diff_iff (e : L.coordinates = D.L) (u : K.coordinates = U.L)
    (f : L.domain → K.domain) :
    L.charts.Diffeomorphism K.charts f univ univ ↔
    ∃ h : L.domain ≃ₘ⟮𝓡 4,𝓡 4⟯ K.domain, ∀ x, f x = h x := by
  let p := L.modelOf D e
  let q := K.modelOf U u
  have h := (chartModel e).diff_iff (chartModel u) (f := f) (s := univ) (t := univ)
    (a := p.express q f) (fun x _ => p.express_apply q f x)
  rw [Classifying.Realization.full,Classifying.Realization.full] at h
  refine h.trans ((p.diff_iff q).trans ?_)
  apply exists_congr
  intro d
  apply forall_congr'
  intro x
  rw [p.express_apply]
  exact q.emb.injective.eq_iff

end Appendix.Link
end Brunnian
