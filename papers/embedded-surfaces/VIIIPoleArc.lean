import VIIIFrameNormal
import EmbeddedSurfaces.Geometry.RimPole

/-! The smooth signed parameter through the missing point of a stereographic line. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped InnerProductSpace ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.KnotChoice.PalaisArc
open Rim

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance sphereDim : Fact (Module.finrank ℝ (Euclid (n+1))=n+1) := ⟨finrank_euclideanSpace_fin⟩

def coordinates (p : StandardSphere n) (L : Euclid n≃L[ℝ] E) :
    PartialDiffeomorph (𝓡 n) 𝓘(ℝ,E) (StandardSphere n) E ∞ where
  __ := puncture p L
  contMDiffOn_toFun := by
    have h:=IsManifold.subset_maximalAtlas (I:=𝓡 n) (n:=∞)
      (show stereographic' n p ∈ atlas (Euclid n) (StandardSphere n) from ⟨p,rfl⟩)
    exact L.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas h).mono inter_subset_left)
  contMDiffOn_invFun := by
    have h:=IsManifold.subset_maximalAtlas (I:=𝓡 n) (n:=∞)
      (show stereographic' n p ∈ atlas (Euclid n) (StandardSphere n) from ⟨p,rfl⟩)
    exact (contMDiffOn_symm_of_mem_maximalAtlas h).comp L.symm.contDiff.contMDiff.contMDiffOn inter_subset_right

private def south (p : StandardSphere n) := coordinates (-p) (ContinuousLinearEquiv.refl ℝ (Euclid n))
def direction (p : StandardSphere n) (L : Euclid n≃L[ℝ] E) (d : E) :=
  south p ((puncture p L).symm d)
def arc (p : StandardSphere n) (L : Euclid n≃L[ℝ] E) (d : E) (s : ℝ) :=
  (south p).symm (s • direction p L d)

private theorem south_zero (p : StandardSphere n) : south p p=0 := by
  change (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜:=ℝ) n (ne_zero_of_mem_unit_sphere (-p))).repr
    ((stereographic (norm_eq_of_mem_sphere (-p))) p)=0
  rw [stereographic_neg_apply p,map_zero]

@[simp] theorem arc_zero (p : StandardSphere n) (L : Euclid n≃L[ℝ] E) (d : E) : arc p L d 0=p := by
  rw [arc,zero_smul,←south_zero p]
  apply (south p).left_inv
  change p∈(puncture (-p) _).source
  simp [ne_neg_of_mem_unit_sphere ℝ p]

private theorem finite_ne {p : StandardSphere n} {L : Euclid n≃L[ℝ] E}
    {d : E} (hd : d≠0) : (puncture p L).symm d≠ -p := by
  intro eqn
  have hit : puncture p L (-p)=d:=eqn ▸ (puncture p L).right_inv (x:=d) (by simp)
  change L ((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜:=ℝ) n (ne_zero_of_mem_unit_sphere p)).repr
    ((stereographic (norm_eq_of_mem_sphere p)) (-p)))=d at hit
  exact hd (by simpa [stereographic_apply_neg] using hit.symm)

private theorem direction_ne (p : StandardSphere n) (L : Euclid n≃L[ℝ] E) {d : E} (hd : d≠0) :
    direction p L d ≠ 0 := by
  intro h
  rw [direction,←south_zero p] at h
  have eqn := (south p).injOn (x₁:=(puncture p L).symm d) (x₂:=p)
    (show (puncture p L).symm d∈(puncture (-p) _).source by simp [finite_ne hd])
    (show p∈(puncture (-p) _).source by simp [ne_neg_of_mem_unit_sphere ℝ p]) h
  have h' := (puncture p L).map_target (x:=d) (by simp)
  simp [eqn] at h'

private theorem scaling {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {v : V} (hv : ‖v‖=1) {w : (ℝ ∙ v)ᗮ} (hw : w≠0) {t : ℝ} (ht : t≠0) :
    (stereographic (v := -v) (by simpa using hv)) ((stereographic hv).symm (t • w)) =
      t⁻¹ • (stereographic (v := -v) (by simpa using hv)) ((stereographic hv).symm w) := by
  apply Subtype.ext
  simp only [Submodule.coe_smul_of_tower, Pole.antipodal_stereographic hv _ (smul_ne_zero ht hw),
    Pole.antipodal_stereographic hv _ hw,smul_smul,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  congr 1
  field_simp

theorem arc_reciprocal (p : StandardSphere n) (L : Euclid n≃L[ℝ] E) {d : E} (hd : d≠0)
    {t : ℝ} (ht : t≠0) : arc p L d t⁻¹=(puncture p L).symm (t • d) := by
  have m : (puncture p L).symm (t • d)∈(south p).source := by
    change _∈(puncture (-p) _).source
    simp [finite_ne (L:=L) (smul_ne_zero ht hd)]
  rw [arc,←(south p).left_inv m]
  apply congrArg (south p).symm
  let a := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜:=ℝ) n (ne_zero_of_mem_unit_sphere p)).repr
  let b := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜:=ℝ) n (ne_zero_of_mem_unit_sphere (-p))).repr
  change t⁻¹ • b ((stereographic (norm_eq_of_mem_sphere (-p))) ((stereographic (norm_eq_of_mem_sphere p)).symm (a.symm (L.symm d)))) =
    b ((stereographic (norm_eq_of_mem_sphere (-p))) ((stereographic (norm_eq_of_mem_sphere p)).symm (a.symm (L.symm (t • d)))))
  rw [map_smul,map_smul,←map_smul]
  apply congrArg b
  exact (scaling (norm_eq_of_mem_sphere p) (w:=a.symm (L.symm d)) (by simpa using hd) ht).symm

theorem arc_smooth (p : StandardSphere n) (L : Euclid n≃L[ℝ] E) (d : E) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 n) ∞ (arc p L d) := by
  have h:= (south p).contMDiffOn_invFun
  change ContMDiffOn _ _ _ _ (puncture (-p) _).target at h
  rw [puncture_target,contMDiffOn_univ] at h
  exact h.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (direction p L d)).contDiff.contMDiff

theorem arc_regular_at (p : StandardSphere n) (L : Euclid n≃L[ℝ] E) {d : E} (hd : d≠0) (r : ℝ) :
    Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) (arc p L d) r) := by
  let a:= (ContinuousLinearMap.id ℝ ℝ).smulRight (direction p L d)
  have m : a r ∈ (south p).target := by change _∈(puncture (-p) _).target; simp
  have localD := (south p).symm.isLocalDiffeomorphAt _ _ _ m
  change Injective (mfderiv _ _ ((south p).symm ∘ a) r)
  rw [mfderiv_comp r (localD.mdifferentiableAt (by simp)) (a.differentiable.mdifferentiable _),
    mfderiv_eq_fderiv,a.fderiv]
  apply (localD.isInvertible_mfderiv (by simp)).injective.comp
  apply (injective_iff_map_eq_zero a).mpr
  intro z hz
  exact (smul_eq_zero.mp (show z • direction p L d=0 from hz)).resolve_right (direction_ne p L hd)

theorem arc_injective (p : StandardSphere n) (L : Euclid n≃L[ℝ] E) {d : E} (hd : d≠0) :
    Injective (arc p L d) := by
  intro x y eqn
  have m (z : ℝ) : z • direction p L d∈(south p).target := by change _∈(puncture (-p) _).target; simp
  have h:=(south p).symm.injOn (m x) (m y) eqn
  exact (smul_left_injective ℝ (direction_ne p L hd)) h

end EmbeddedSurfaces.Geometry.KnotChoice.PalaisArc
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.PalaisArc.arc_reciprocal
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.PalaisArc.arc_regular_at
