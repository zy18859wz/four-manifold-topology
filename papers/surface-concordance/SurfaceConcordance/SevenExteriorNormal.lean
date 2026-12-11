import SurfaceConcordance.SevenExteriorInputs
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import SurfaceConcordance.RegularCoincidences
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The normal coordinate restricted to a transverse surface is locally invertible. -/
noncomputable section
namespace SurfaceConcordance.Exterior
open Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open Manifold Geometric Filter
variable {S K W : Type*} [TopologicalSpace S] [TopologicalSpace K] [TopologicalSpace W]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 2) K] [ChartedSpace (Euc 4) W]

theorem normal_surj (f : C(S,W)) (d : C(K,W)) (s : S) (t : K)
    (meet : f s = d t) (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)
    (sd : ContMDiff (𝓡 2) (𝓡 4) ∞ d)
    (reg : NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (f ∘ Prod.fst) (d ∘ Prod.snd) (s,t))
    (n : W → Euc 2) (sn : ContMDiffAt (𝓡 4) (𝓡 2) ∞ n (f s))
    (zero : n ∘ f =ᶠ[𝓝 s] fun _ => 0)
    (rank : Function.Surjective (mfderiv (𝓡 4) (𝓡 2) n (f s))) :
    Function.Surjective (mfderiv (𝓡 2) (𝓡 2) (n ∘ d) t) := by
  let J := (𝓡 2).prod (𝓡 2)
  let z : S × K := (s,t)
  have dn := sn.mdifferentiableAt (by simp)
  have df := sf.mdifferentiable (by simp) s
  have dd := sd.mdifferentiable (by simp) t
  intro y
  obtain ⟨v,hv⟩ := rank (-y)
  obtain ⟨w,hw⟩ := reg v
  let l := mfderiv J (𝓡 2) Prod.fst z w
  let r := mfderiv J (𝓡 2) Prod.snd z w
  refine ⟨r,?_⟩
  have d₁ := mfderiv_comp_apply s dn df l
  erw [zero.mfderiv_eq (I:=𝓡 2) (I':=𝓡 2),mfderiv_const] at d₁
  have a : mfderiv (𝓡 4) (𝓡 2) n (f s) (mfderiv (𝓡 2) (𝓡 4) f s l) = 0 := by
    rw [← d₁]
    rfl
  have b := mfderiv_comp_apply_of_eq t dn dd meet.symm r
  have dL := mfderiv_comp_apply z (I:=J) (f:=Prod.fst) df mdifferentiableAt_fst w
  have dR := mfderiv_comp_apply z (I:=J) (f:=Prod.snd) dd mdifferentiableAt_snd w
  have tot : mfderiv (𝓡 4) (𝓡 2) n (f s)
      ((show TangentSpace (𝓡 4) (f s) from mfderiv J (𝓡 4) (f ∘ Prod.fst) z w) -
       (show TangentSpace (𝓡 4) (f s) from mfderiv J (𝓡 4) (d ∘ Prod.snd) z w)) =
        (show Euc 2 from -y) :=
    (congrArg (fun p : Euc 4 => (show Euc 2 from mfderiv (𝓡 4) (𝓡 2) n (f s) p)) hw).trans hv
  erw [map_sub,dL,dR,a,← b,zero_sub] at tot
  exact neg_injective tot

theorem normal_inverse [IsManifold (𝓡 2) ∞ K] (g : K → Euc 2) (t : K)
    (sg : ContMDiffAt (𝓡 2) (𝓡 2) ∞ g t) (gt : g t = 0)
    (rank : Function.Surjective (mfderiv (𝓡 2) (𝓡 2) g t)) :
    ∃ h : Euc 2 → K,h 0 = t ∧ ∀ᶠ v in 𝓝 (0 : Euc 2),ContinuousAt h v ∧ g (h v) = v := by
  let c := chartAt (Euc 2) t
  let u := c t
  let F := g ∘ c.symm
  have ct : t ∈ c.source := mem_chart_source _ _
  have ht : u ∈ c.target := c.map_source ct
  have hs : c.symm u = t := c.left_inv ct
  have hc : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c.symm u :=
    (contMDiffOn_chart_symm (I:=𝓡 2) (x:=t)).contMDiffAt (c.open_target.mem_nhds ht)
  have hs' : ContMDiffAt (𝓡 2) (𝓡 2) ∞ g (c.symm u) := by rw [hs]; exact sg
  have fd : ContDiffAt ℝ ∞ F u := (hs'.comp u hc).contDiffAt
  have dg : Function.Surjective (mfderiv (𝓡 2) (𝓡 2) g (c.symm u)) := by rw [hs]; exact rank
  have dc := (mdifferentiable_chart (I:=𝓡 2) t).symm.mfderiv_surjective ht
  have surj : Function.Surjective (fderiv ℝ F u) := by
    have eq : Function.Surjective (mfderiv (𝓡 2) (𝓡 2) (g ∘ c.symm) u) := by
      rw [mfderiv_comp u (hs'.mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp))]
      exact dg.comp dc
    rw [mfderiv_eq_fderiv] at eq
    exact eq
  let L := fderiv ℝ F u
  let e : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr surj))
    (LinearMap.range_eq_top.mpr surj)
  have deriv : HasFDerivAt F (e : Euc 2 →L[ℝ] Euc 2) u :=
    (fd.differentiableAt (by simp)).hasFDerivAt
  let k := fd.toOpenPartialHomeomorph F deriv (by simp)
  have ku : u ∈ k.source := fd.mem_toOpenPartialHomeomorph_source deriv (by simp)
  have k0 : k u = 0 := by change g (c.symm u) = 0; rw [hs,gt]
  have k0' : k.symm 0 = u := by rw [← k0,k.left_inv ku]
  have h0 : (0 : Euc 2) ∈ k.target := k0 ▸ k.map_source ku
  refine ⟨c.symm ∘ k.symm,by simp [k0',hs],?_⟩
  have vt : k.symm 0 ∈ c.target := k0'.symm ▸ ht
  filter_upwards [k.open_target.mem_nhds h0,
    (k.continuousAt_symm h0).preimage_mem_nhds (c.open_target.mem_nhds vt)] with v hv hv'
  exact ⟨(c.continuousAt_symm hv').comp (k.continuousAt_symm hv),k.right_inv hv⟩

end SurfaceConcordance.Exterior
