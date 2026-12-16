module

public import Brunnian.Appendix.Slide
public import Brunnian.Appendix.Turn

/-!
# Independence of the center, normal coordinates and sense of rotation

For a connected smooth component it suffices to use one specified normal
circle. The chart used to exhibit the meridian may differ from that one,
even in the topological category.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix
open Set Function Real

variable {n m : ℕ} {L : Link n m} {i : Fin m}
    {b : L.Complement} {μ : FundamentalGroup L.Complement b}

def reflectNormal (n : ℕ) : Model n ≃ₜ Model n where
  toFun x := (x.1,x.2.1,-x.2.2)
  invFun x := (x.1,x.2.1,-x.2.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem Link.IsMeridian.inv (h : L.IsMeridian b i μ) : L.IsMeridian b i μ⁻¹ := by
  obtain ⟨a,ha,hp,hc,x,β,γ,turn,rfl⟩ := h
  refine ⟨a ∘ reflectNormal n,ha.comp (reflectNormal n).isOpenEmbedding,?_,?_,
    x,β,γ.symm,?_,?_⟩
  · intro u v
    change a (u,v.1,-v.2) ∈ L.support ↔ v = 0
    rw [hp]
    rcases v with ⟨w,t⟩
    simp
  · change a (0,0,-0) ∈ L.component i
    rw [neg_zero]
    exact hc
  · intro t
    change (γ (unitInterval.symm t)).val = a (0,cos (2*π*t.val),-sin (2*π*t.val))
    rw [turn,unitInterval.coe_symm_eq,mul_sub,mul_one,cos_two_pi_sub,sin_two_pi_sub]
  · rw [← based,← based,← map_inv]
    rfl

theorem PairChart.Turns.meridian {A : PairChart L} (h : A.Turns b μ)
    (hc : A.a 0 ∈ L.component i) : L.IsMeridian b i μ := by
  obtain ⟨β,p⟩ := h
  have H : L.IsMeridian b i (loopClass ((β.trans A.circle).trans β.symm)) :=
    ⟨A.a,A.op,A.pair,hc,A.foot,β,A.circle,A.circle_eq,rfl⟩
  rcases p with p|p
  · exact p.symm ▸ H
  · exact p.symm ▸ H.inv

theorem Link.IsMeridian.chart (h : L.IsMeridian b i μ) :
    ∃ A : PairChart L, A.a 0 ∈ L.component i ∧ A.Turns b μ := by
  obtain ⟨a,ha,hp,hc,x,β,γ,turn,rfl⟩ := h
  let A : PairChart L := ⟨a,ha,hp⟩
  have eq (t : unitInterval) : γ t = A.circle t :=
    Subtype.ext ((turn t).trans (A.circle_eq t).symm)
  have hx : x = A.foot := γ.source.symm.trans ((eq 0).trans A.circle.source)
  subst x
  have e : γ = A.circle := Path.ext (funext eq)
  subst γ
  exact ⟨A,hc,β,Signed.refl _⟩

theorem Link.meridian_iff_turns_of_charts (hn : 1 ≤ n)
    (charts : ∀ p ∈ L.component i, ∃ C : PairChart L, C.a 0 = p)
    (A : PairChart L) (hc : A.a 0 ∈ L.component i) :
    L.IsMeridian b i μ ↔ A.Turns b μ := by
  refine ⟨fun h => ?_,fun h => h.meridian hc⟩
  obtain ⟨B,hB,p⟩ := h.chart
  exact A.turns_iff.mpr ((B.sameComponent A hn hB hc charts).mp (B.turns_iff.mp p))

end Brunnian.Appendix
