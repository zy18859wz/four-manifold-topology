module

public import Brunnian.AppendixTube.Exterior
public import Brunnian.Bouquet.GraphCircle
public import Brunnian.Appendix.SmoothMeridian

/-!
# Face circles are genuine meridians

The chart in the link direction is centered at an arbitrary point of
the parametrizing sphere. The standard turn on each face agrees
pointwise with the trigonometric circle in this chart of the pair.
The identification of loop classes respects arbitrary basing paths.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube
open Set Function Topology Appendix unitInterval Bouquet

variable {n m : ℕ} {L : Link n m}

def centered (u : S n) : E n → S n :=
  (chartAt (E n) u).symm ∘ Homeomorph.addRight (chartAt (E n) u u)

theorem sphere_target (u : S n) : (chartAt (E n) u).target = univ := by
  let _ : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  exact stereographic'_target (-u)

theorem centered_open (u : S n) : IsOpenEmbedding (centered u) :=
  ((chartAt (E n) u).symm.isOpenEmbedding (sphere_target u)).comp
    (Homeomorph.addRight _).isOpenEmbedding

@[simp] theorem centered_zero (u : S n) : centered u 0 = u := by
  change (chartAt (E n) u).symm (0 + chartAt (E n) u u) = _
  rw [zero_add]
  exact (chartAt (E n) u).left_inv (mem_chart_source _ _)

theorem turn_eq (t : I) : (Wedge.turn t).val = Complex.equivRealProdCLM.symm
    (Real.cos (2*Real.pi*t.val),Real.sin (2*Real.pi*t.val)) := by
  change (AddCircle.homeomorphCircle one_ne_zero (t.val : AddCircle (1:ℝ))).val = _
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one,
    Circle.coe_exp,Complex.exp_mul_I,Complex.equivRealProdCLM_symm_apply,
    Complex.ofReal_cos,Complex.ofReal_sin]

namespace Tubes
variable (T : Tubes L)

def chart (i : Fin m) (u : S n) : PairChart L where
  a := T.map i ∘ Prod.map (centered u) Complex.equivRealProdCLM.symm
  op := (T.op i).comp ((centered_open u).prodMap
    Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding)
  pair := by
    intro x v
    rw [comp_apply,T.support]
    exact Complex.equivRealProdCLM.symm.map_eq_zero_iff

@[simp] theorem chart_zero (i : Fin m) (u : S n) :
    (T.chart i u).a 0 = L.param i u := by
  change T.map i (centered u 0,Complex.equivRealProdCLM.symm 0) = _
  rw [centered_zero,map_zero,T.core]

def meridian (i : Fin m) (u : S n) :
    Path (T.face i (u,1)) (T.face i (u,1)) where
  toFun t := T.face i (u,Wedge.turn t)
  continuous_toFun := (T.face i).continuous.comp (continuous_const.prodMk Wedge.turn.continuous)
  source' := by simp
  target' := by simp

@[simp] theorem meridian_apply (i : Fin m) (u : S n) (t : I) :
    T.meridian i u t = T.face i (u,Wedge.turn t) := rfl

theorem meridian_turn (i : Fin m) (u : S n) (t : I) :
    (T.meridian i u t).val =
    (T.chart i u).a (0,Real.cos (2*Real.pi*t.val),Real.sin (2*Real.pi*t.val)) := by
  change T.map i (u,(Wedge.turn t).val) =
    T.map i (centered u 0,Complex.equivRealProdCLM.symm _)
  rw [centered_zero,turn_eq]

theorem isMeridian_external (i : Fin m) (u : S n)
    {b : L.Complement} (β : Path b (T.incl (T.face i (u,1)))) :
    L.IsMeridian b i ((basing β).conj (loopClass ((T.meridian i u).map T.incl.continuous))) :=
  ⟨(T.chart i u).a,(T.chart i u).op,(T.chart i u).pair,⟨u,(T.chart_zero i u).symm⟩,
    _,β,_,T.meridian_turn i u,based _ _⟩

theorem isMeridian (i : Fin m) (u : S n) {b : T.X} (β : Path b (T.face i (u,1))) :
    L.IsMeridian (T.incl b) i (T.π b ((basing β).conj (loopClass (T.meridian i u)))) := by
  rw [based,T.π_loop,Path.map_trans,Path.map_trans,← Path.map_symm,← based]
  exact T.isMeridian_external i u (β.map T.incl.continuous)

theorem isMeridian_signed (i : Fin m) (u : S n) {b : T.X} (β : Path b (T.face i (u,1)))
    {μ : FundamentalGroup T.X b} (h : Signed μ ((basing β).conj (loopClass (T.meridian i u)))) :
    L.IsMeridian (T.incl b) i (T.π b μ) := by
  rcases h with rfl | rfl
  · exact T.isMeridian i u β
  · rw [map_inv]
    exact (T.isMeridian i u β).inv

theorem smoothMeridian (hn : 1 ≤ n) (i : Fin m) (u : S n) {b : T.X}
    (β : Path b (T.face i (u,1))) :
    L.SmoothMeridian (T.incl b) i (T.π b ((basing β).conj (loopClass (T.meridian i u)))) :=
  (Link.smoothMeridian_iff hn).mpr (T.isMeridian i u β)

end Tubes
end Brunnian.AppendixTube
