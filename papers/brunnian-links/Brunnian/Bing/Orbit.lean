module

public import Brunnian.Bing.Arcs
public import Brunnian.Bing.Angle

/-!
# An entire period represents the embedded core

The pointwise formula in angles induces the actual fundamental group
map of the embedded circle, with the whisker at its chosen basepoint.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open CategoryTheory Set Function Real KnotUnits

theorem negative_period (a : ℝ) (t : unitInterval) :
    AddCircle.zsmulLoop period a (-1) t =
      ((segment (a + period) a t : ℝ) : AddCircle period) := by
  rw [AddCircle.zsmulLoop_apply,neg_one_zsmul]
  have he : segment (a + period) a t = -(t.val * period) + a + period := by
    change (1-t.val)*(a+period)+t.val*a = _
    ring
  rw [he,AddCircle.coe_add,AddCircle.coe_period,add_zero,AddCircle.coe_add,AddCircle.coe_neg]

variable {X : Four} {f : V → V}

theorem arc_represents (model : ∃ C : Body 1, C.pts = sphere 1)
    (δ : Basings X) (h : IsEmb f (sphere 1) X.pts)
    (γ : C(ℝ,X.pts)) (he : ∀ t, (γ t).val = f (axis t)) (a : ℝ) :
    Represents X f (arc δ γ a (a+period)) := by
  let C := basedCircle model a
  let F : C(C.pts,X.pts) := h.map
  let e := δ (F C.base)
  let i : Emb C X := ⟨f,e.conj.toMonoidHom.comp ((FundamentalGroupoid.map F).mapEnd C.obj),
    h,F,fun _ => rfl,e,fun _ => rfl⟩
  obtain ⟨u,hu⟩ := circle_generator a
  refine ⟨C,i,u,rfl,rfl,?_⟩
  change i.π (u zGen) = _
  rw [hu]
  let p := (AddCircle.zsmulLoop period a (-1)).map polar.continuous
  change basedPath δ (p.map F.continuous) = _
  apply basedPath_eq
  intro t
  apply Subtype.ext
  change f (polar (AddCircle.zsmulLoop period a (-1) t)).val = (γ (segment _ _ t)).val
  rw [negative_period,polar_coe,he]

end Brunnian.Bing
