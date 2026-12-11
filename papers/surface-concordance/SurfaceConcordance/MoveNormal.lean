import SurfaceConcordance.JetNormal
import SurfaceConcordance.MoveSmooth

/-! Transversality can be transported from parametrizations of the two
source sheets. No transversality or local chart formula is assumed of
the track itself. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}

section
variable {D U E F H K M Y : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace H M] [ChartedSpace K Y]
    {J : ModelWithCorners ℝ E H} {L : ModelWithCorners ℝ F K}

theorem mapped_normal {p q : D → U} {a b : D → M} {k : U → Y} {A : M → Y} {x : D} {u : U}
    (hA : ContMDiff J L ∞ A) (ha : ContMDiffAt 𝓘(ℝ,D) J ∞ a x)
    (hb : ContMDiffAt 𝓘(ℝ,D) J ∞ b x) (hk : ContMDiffAt 𝓘(ℝ,U) L ∞ k u)
    (hp : ContDiffAt ℝ ∞ p x) (hq : ContDiffAt ℝ ∞ q x)
    (ep : p x = u) (eq : q x = u)
    (left : A ∘ a =ᶠ[𝓝 x] k ∘ p) (right : A ∘ b =ᶠ[𝓝 x] k ∘ q)
    (surj : Function.Surjective (fun v : U => (show F from mfderiv 𝓘(ℝ,U) L k u v)))
    (span : ∀ w, ∃ l r, fderiv ℝ p x l + fderiv ℝ q x r = w) :
    NormalSurjective (J.prod J) L (A ∘ Prod.fst) (A ∘ Prod.snd) (a x,b x) := by
  intro w
  obtain ⟨v,hv⟩ := surj w
  obtain ⟨l,r,h⟩ := span v
  let z := mfderiv 𝓘(ℝ,D) J a x l
  let y := mfderiv 𝓘(ℝ,D) J b x r
  refine ⟨(z,-y),?_⟩
  have d₁ := mfderiv_comp_apply x (hA.mdifferentiable (by simp) (a x)) (ha.mdifferentiableAt (by simp)) l
  have d₂ := mfderiv_comp_apply x (hA.mdifferentiable (by simp) (b x)) (hb.mdifferentiableAt (by simp)) r
  erw [left.mfderiv_eq (I:=𝓘(ℝ,D)) (I':=L),mfderiv_comp_apply_of_eq x
    (hk.mdifferentiableAt (by simp)) (hp.contMDiffAt.mdifferentiableAt (by simp)) ep,mfderiv_eq_fderiv] at d₁
  erw [right.mfderiv_eq (I:=𝓘(ℝ,D)) (I':=L),mfderiv_comp_apply_of_eq x
    (hk.mdifferentiableAt (by simp)) (hq.contMDiffAt.mdifferentiableAt (by simp)) eq,mfderiv_eq_fderiv] at d₂
  have total : (show F from mfderiv 𝓘(ℝ,U) L k u
    ((show TangentSpace 𝓘(ℝ,U) u from fderiv ℝ p x l) + (show TangentSpace 𝓘(ℝ,U) u from fderiv ℝ q x r))) = w :=
    (congrArg (fun d : U => (show F from mfderiv 𝓘(ℝ,U) L k u d)) h).trans hv
  erw [map_add,d₁,d₂] at total
  have ha' := hA.mdifferentiable (by simp) (a x)
  have hb' := hA.mdifferentiable (by simp) (b x)
  have da := mfderiv_comp_apply (a x,b x) (I:=J.prod J) (f:=Prod.fst) ha' mdifferentiableAt_fst (z,-y)
  have db := mfderiv_comp_apply (a x,b x) (I:=J.prod J) (f:=Prod.snd) hb' mdifferentiableAt_snd (z,-y)
  rw [mfderiv_fst] at da
  rw [mfderiv_snd] at db
  have ht := congrArg₂ (fun x y : F => x - y) da db
  refine ht.trans ?_
  change (show F from mfderiv J L A (a x) z) - (show F from mfderiv J L A (b x) (-y)) = w
  have neg := map_neg (mfderiv J L A (b x)) y
  exact (congrArg (fun t : F => (show F from mfderiv J L A (a x) z) - t) neg).trans
    ((sub_neg_eq_add _ _).trans total)
end
end SurfaceConcordance.Band


