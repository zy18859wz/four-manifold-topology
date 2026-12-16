module

public import Brunnian.AppendixTube.Inverse
public import Brunnian.AppendixTube.Meridian

/-!
# Smooth tubular pair charts

The centered charts used for the meridian calculation are smooth
charts in both directions for any smooth tube system.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube
open Set Function Topology Filter Appendix Manifold
open scoped Manifold ContDiff

variable {n m : ℕ} {L : Link n m}

def uncenter (u v : S n) : E n := chartAt (E n) u v - chartAt (E n) u u

theorem centered_smooth (u : S n) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (centered u) := by
  have h : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (chartAt (E n) u).symm
      (chartAt (E n) u).target := contMDiffOn_chart_symm
  rw [sphere_target,contMDiffOn_univ] at h
  have k : ContDiff ℝ ∞ (fun v : E n => v + chartAt (E n) u u) :=
    contDiff_id.add contDiff_const
  exact h.comp k.contMDiff

theorem center_mem (u : S n) (x : E n) :
    x + chartAt (E n) u u ∈ (chartAt (E n) u).target := by rw [sphere_target]; trivial

@[simp] theorem uncenter_centered (u : S n) (x : E n) : uncenter u (centered u x) = x := by
  change chartAt (E n) u ((chartAt (E n) u).symm (x + chartAt (E n) u u)) -
    chartAt (E n) u u = _
  rw [(chartAt (E n) u).right_inv (center_mem u x),add_sub_cancel_right]

theorem uncenter_smooth (u : S n) (x : E n) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ (uncenter u) (centered u x) := by
  have h : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (chartAt (E n) u)
      (chartAt (E n) u).source := contMDiffOn_chart
  have e : centered u x ∈ (chartAt (E n) u).source :=
    (chartAt (E n) u).map_target (center_mem u x)
  have k : ContDiff ℝ ∞ (fun v : E n => v - chartAt (E n) u u) :=
    contDiff_id.sub contDiff_const
  exact k.contMDiff.contMDiffAt.comp _ (h.contMDiffAt ((chartAt _ u).open_source.mem_nhds e))

namespace Tubes
variable (T : Tubes L)

def chartBack (i : Fin m) (u : S n) (y : S (n+2)) : Model n :=
  (uncenter u (T.inverse i y).1,Complex.equivRealProdCLM (T.inverse i y).2)

theorem chartBack_left (i : Fin m) (u : S n) :
    LeftInverse (T.chartBack i u) (T.chart i u).a := by
  rintro ⟨v,w⟩
  simp only [chartBack,chart,comp_apply,Prod.map_apply,T.inverse_left,
    uncenter_centered,ContinuousLinearEquiv.apply_symm_apply]

theorem chart_smooth (h : T.Smooth) (i : Fin m) (u : S n) :
    (T.chart i u).Smooth := by
  refine ⟨?_,T.chartBack i u,T.chartBack_left i u,?_⟩
  · exact (h i).contMDiff.comp
      (((centered_smooth u).comp contDiff_fst.contMDiff).prodMk
        (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp contDiff_snd.contMDiff))
  rintro _ ⟨p,rfl⟩
  let a := (centered u p.1,Complex.equivRealProdCLM.symm p.2)
  have s := T.inverse_smooth h i a
  have e : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (uncenter u) (T.inverse i (T.map i a)).1 := by
    rw [T.inverse_left]
    exact uncenter_smooth u p.1
  have left := e.comp (T.map i a) (f := fun x => (T.inverse i x).1) s.fst
  have right := Complex.equivRealProdCLM.contDiff.contMDiff.contMDiffAt.comp
    (T.map i a) (f := fun x => (T.inverse i x).2) s.snd
  exact (left.prodMk_space right).contMDiffWithinAt

private theorem turns_of_eq (A : PairChart L) {b x : L.Complement} (β : Path b x) (γ : Path x x)
    (eq : ∀ t, γ t = A.circle t) {μ : FundamentalGroup L.Complement b}
    (s : Signed μ (loopClass ((β.trans γ).trans β.symm))) : A.Turns b μ := by
  have hx : x = A.foot := γ.source.symm.trans ((eq 0).trans A.circle.source)
  subst x
  have e : γ = A.circle := Path.ext (funext eq)
  subst γ
  exact ⟨β,s⟩

theorem chart_turns (i : Fin m) (u : S n) {b : T.X} (β : Path b (T.face i (u,1)))
    {μ : FundamentalGroup T.X b}
    (s : Signed μ ((basing β).conj (loopClass (T.meridian i u)))) :
    (T.chart i u).Turns (T.incl b) (T.π b μ) := by
  have j := s.map (T.π b)
  rw [based,T.π_loop,Path.map_trans,Path.map_trans,← Path.map_symm] at j
  exact turns_of_eq _ _ _ (fun t =>
    Subtype.ext ((T.meridian_turn i u t).trans ((T.chart i u).circle_eq t).symm)) j

theorem smoothMeridian_tube (h : T.Smooth) (i : Fin m) (u : S n)
    {b : T.X} (β : Path b (T.face i (u,1))) {μ : FundamentalGroup T.X b}
    (s : Signed μ ((basing β).conj (loopClass (T.meridian i u)))) :
    L.SmoothMeridian (T.incl b) i (T.π b μ) :=
  ⟨T.chart i u,T.chart_smooth h i u,⟨u,(T.chart_zero i u).symm⟩,T.chart_turns i u β s⟩

end Tubes
end Brunnian.AppendixTube
