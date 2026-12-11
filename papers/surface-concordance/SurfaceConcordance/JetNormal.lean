import SurfaceConcordance.GenericTracks
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! A normal derivative in local Euclidean coordinates. Only local
right inverses are used, with no fixed choice of an atlas or model. -/
noncomputable section
namespace SurfaceConcordance.Jet
open Set Topology Filter
open scoped Manifold ContDiff
variable {E F H K P Y U V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace Y]
    [ChartedSpace H P] [ChartedSpace K Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ModelWithCorners ℝ E H} {K' : ModelWithCorners ℝ F K}

theorem surjective_section {a : P → Y} {b : Y → P} {x : P} {y : Y}
    (sa : ContMDiffAt J K' ∞ a x) (sb : ContMDiffAt K' J ∞ b y)
    (eq : b y = x) (right : a ∘ b =ᶠ[𝓝 y] id) :
    Function.Surjective (fun v : E => (show F from mfderiv J K' a x v)) := by
  intro w
  refine ⟨mfderiv K' J b y w,?_⟩
  have hd := mfderiv_comp_apply_of_eq y
    (sa.mdifferentiableAt (by simp)) (sb.mdifferentiableAt (by simp)) eq w
  rw [right.mfderiv_eq (I:=K') (I':=K'),mfderiv_id] at hd
  exact hd.symm

theorem normal_local {a b : P → Y} {z : P} {u : U} {j : U → P} {k : Y → V}
    (reg : NormalSurjective J K' a b z) (eq : a z = b z)
    (ha : ContMDiffAt J K' ∞ a z) (hb : ContMDiffAt J K' ∞ b z)
    (hj : ContMDiffAt 𝓘(ℝ,U) J ∞ j u) (hjz : j u = z)
    (hk : ContMDiffAt K' 𝓘(ℝ,V) ∞ k (a z))
    (sj : Function.Surjective (fun v : U => (show E from mfderiv 𝓘(ℝ,U) J j u v)))
    (sk : Function.Surjective (fun v : F => (show V from mfderiv K' 𝓘(ℝ,V) k (a z) v))) :
    ContDiffAt ℝ ∞ (fun t => k (a (j t)) - k (b (j t))) u ∧
    Function.Surjective (fderiv ℝ (fun t => k (a (j t)) - k (b (j t))) u) := by
  have ha' := ha.comp_of_eq hj hjz
  have hb' := hb.comp_of_eq hj hjz
  have ea : (a ∘ j) u = a z := congrArg a hjz
  have eb : (b ∘ j) u = a z := (congrArg b hjz).trans eq.symm
  have ca := (hk.comp_of_eq ha' ea).contDiffAt
  have cb := (hk.comp_of_eq hb' eb).contDiffAt
  refine ⟨ca.sub cb,?_⟩
  change Function.Surjective (fderiv ℝ (k ∘ a ∘ j - k ∘ b ∘ j) u)
  rw [((ca.differentiableAt (by simp)).hasFDerivAt.sub
    (cb.differentiableAt (by simp)).hasFDerivAt).fderiv]
  intro w
  obtain ⟨r,hr⟩ := sk w
  obtain ⟨t,ht⟩ := reg r
  obtain ⟨v,hv⟩ := sj t
  refine ⟨v,?_⟩
  have da := mfderiv_comp_apply_of_eq u (hk.mdifferentiableAt (by simp))
    (ha'.mdifferentiableAt (by simp)) ea v
  have db := mfderiv_comp_apply_of_eq u (hk.mdifferentiableAt (by simp))
    (hb'.mdifferentiableAt (by simp)) eb v
  erw [mfderiv_eq_fderiv,mfderiv_comp_apply_of_eq u
    (ha.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp)) hjz v] at da
  erw [mfderiv_eq_fderiv,mfderiv_comp_apply_of_eq u
    (hb.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp)) hjz v] at db
  have d : (show V from mfderiv K' 𝓘(ℝ,V) k (a z)
      (mfderiv J K' a z t - (show TangentSpace K' (a z) from mfderiv J K' b z t))) = w :=
    (congrArg (fun s : F => (show V from mfderiv K' 𝓘(ℝ,V) k (a z) s)) ht).trans hr
  change (show TangentSpace J z from mfderiv 𝓘(ℝ,U) J j u v) = t at hv
  erw [← hv,map_sub,← da,← db] at d
  exact d

end SurfaceConcordance.Jet
