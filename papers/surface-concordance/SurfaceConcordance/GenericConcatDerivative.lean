import SurfaceConcordance.GenericTracks

/-! Naturality of the differential of the coincidence equations under a
commuting square. A smooth local right inverse on the target suffices. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Set Filter Topology
open scoped Manifold ContDiff
variable {E F H K P Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace Y]
  [ChartedSpace H P] [ChartedSpace K Y]
variable {J : ModelWithCorners ℝ E H} {J' : ModelWithCorners ℝ F K}

theorem tangent_surj_of_local_section {k l : Y → Y} {x : Y}
    (hk : ContMDiff J' J' ∞ k) (hl : ContMDiffAt J' J' ∞ l (k x))
    (e : l (k x) = x) (r : k ∘ l =ᶠ[𝓝 (k x)] id) :
    Function.Surjective (fun v : F => (show F from mfderiv J' J' k x v)) := by
  intro w
  refine ⟨mfderiv J' J' l (k x) w,?_⟩
  have hd := mfderiv_comp_apply_of_eq (k x)
    (hk.mdifferentiable (by simp) x) (hl.mdifferentiableAt (by simp)) e w
  rw [r.mfderiv_eq (I:=J') (I':=J'),mfderiv_id] at hd
  exact hd.symm

theorem transport_normal [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {a b a' b' : P → Y} {j : P → P} {k : Y → Y} {z : P}
    (reg : NormalSurjective J J' a b z) (eq : a z = b z)
    (ha : ContMDiff J J' ∞ a) (hb : ContMDiff J J' ∞ b)
    (ha' : ContMDiff J J' ∞ a') (hb' : ContMDiff J J' ∞ b')
    (hj : ContMDiff J J ∞ j) (hk : ContMDiff J' J' ∞ k)
    (s : Function.Surjective (fun v : F => (show F from mfderiv J' J' k (a z) v)))
    (ca : a' ∘ j = k ∘ a) (cb : b' ∘ j = k ∘ b) :
    NormalSurjective J J' a' b' (j z) := by
  intro w
  obtain ⟨u,hu⟩ := s w
  obtain ⟨v,hv⟩ := reg u
  refine ⟨mfderiv J J j z v,?_⟩
  have da := mfderiv_comp_apply z (ha'.mdifferentiable (by simp) (j z))
    (hj.mdifferentiable (by simp) z) v
  have db := mfderiv_comp_apply z (hb'.mdifferentiable (by simp) (j z))
    (hj.mdifferentiable (by simp) z) v
  rw [ca,mfderiv_comp_apply z (hk.mdifferentiable (by simp) (a z))
    (ha.mdifferentiable (by simp) z)] at da
  rw [cb,mfderiv_comp_apply_of_eq z (hk.mdifferentiable (by simp) (a z))
    (hb.mdifferentiable (by simp) z) eq.symm] at db
  have h : (show F from mfderiv J' J' k (a z)
      (mfderiv J J' a z v - (show TangentSpace J' (a z) from mfderiv J J' b z v))) = w := by
    exact (congrArg (fun t : F => (show F from mfderiv J' J' k (a z) t)) hv).trans hu
  rw [map_sub, da, db] at h
  exact h

end SurfaceConcordance.Geometric
