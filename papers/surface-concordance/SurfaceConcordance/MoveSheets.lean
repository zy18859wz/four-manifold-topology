import SurfaceConcordance.MoveSmooth
import SurfaceConcordance.MoveCircle
import SurfaceConcordance.JetNormal

/-! Compare both spatial sheets of the extended track to the explicit
five-dimensional graphs in the same local parametrization. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}

namespace Patch
variable (B : Patch f)

abbrev Source := ℝ × Plane
abbrev Target := Source × Plane
def origin (x : ℝ) : Source := (x,1/2,0)
def axis (x : ℝ) : Target := (origin x,0)
abbrev pos := positiveTrack cutoff 1 1
abbrev neg := negativeTrack cutoff 1 1

def cl (t : ℝ) : I := projIcc 0 1 zero_le_one t

def sheet₁ (v : Source) : S × I := (B.realSurface (v.1,v.2.2),cl v.2.1)
def sheet₂ (v : Source) : S × I := (B.realSurface (v.1-1/2,-v.2.2),cl v.2.1)
def target (v : Target) : X × I := (B.realSpace (v.1.1,v.1.2.2,v.2),cl v.1.2.1)

theorem pos_zero (x : ℝ) : pos (origin x) = axis x := by
  simp [pos,positiveTrack,origin,axis,normalHeight,coordinateScale,residual,cutoff_at_zero]
theorem neg_zero (x : ℝ) : neg (origin x) = axis x := by
  simp [neg,negativeTrack,origin,axis,normalHeight,coordinateScale,residual,cutoff_at_zero]

theorem cl_mid : cl (1/2) = middle := by
  rw [cl,projIcc_of_mem _ (by constructor <;> norm_num : (1/2:ℝ) ∈ Icc (0:ℝ) 1)]
  rfl

theorem first (x : ℝ) : B.sheet₁ (origin x) = B.point x := Prod.ext rfl cl_mid
theorem second (x : ℝ) : B.sheet₂ (origin x) = B.point ((x:UnitAddCircle)+half) := by
  refine Prod.ext (congrArg B.j (Prod.ext ?_ (_root_.neg_zero : -(0:ℝ) = 0))) cl_mid
  change ((x-1/2 : ℝ): UnitAddCircle) = (x : UnitAddCircle) + half
  rw [AddCircle.coe_sub,sub_eq_add_neg]
  exact congrArg ((x:UnitAddCircle) + ·) (neg_eq_of_add_eq_zero_left half_add_half)

theorem unclipped (x : ℝ) :
    ∀ᶠ v in 𝓝 (origin x), collaredTime (cl v.2.1) = v.2.1 := by
  have m : Icc (1/4:ℝ) (3/4) ∈ 𝓝 (origin x).2.1 :=
    Icc_mem_nhds (by norm_num [origin]) (by norm_num [origin])
  filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds m] with v hv
  have h : 1/4 ≤ v.2.1 ∧ v.2.1 ≤ 3/4 := hv
  rw [cl,projIcc_of_mem _ (show v.2.1 ∈ Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)]
  exact collaredTime_middle h.1 h.2

variable (c : Continuous B.move)
theorem first_formula (x : ℝ) :
    (B.track c).map ∘ B.sheet₁ =ᶠ[𝓝 (origin x)] B.target ∘ pos := by
  filter_upwards [unclipped x] with v h
  refine Prod.ext ?_ rfl
  change B.move (B.realSurface (v.1,v.2.2),cl v.2.1) = B.realSpace (v.1,v.2.2,(pos v).2)
  rw [realSurface,B.on_patch,model,h]
  unfold realSpace
  apply congrArg B.P
  simp [pos,positiveTrack,normalHeight,coordinateScale,residual,liftMove,smul_eq_mul]
  <;> ring

theorem second_formula (x : ℝ) :
    (B.track c).map ∘ B.sheet₂ =ᶠ[𝓝 (origin x)] B.target ∘ neg := by
  filter_upwards [unclipped x] with v h
  refine Prod.ext ?_ rfl
  change B.move (B.realSurface (v.1-1/2,-v.2.2),cl v.2.1) = B.P (v.1,v.2.2,(neg v).2)
  rw [realSurface,B.on_patch,model,h,B.fibers]
  right
  refine Prod.ext ?_ (Prod.ext ?_ (negativeTrack_normal cutoff cutoff_even 1 1 v.1 v.2.1 v.2.2))
  · change (v.1 : UnitAddCircle) = ((v.1-1/2 : ℝ):UnitAddCircle) + half
    rw [AddCircle.coe_sub,half,sub_add_cancel]
  · exact (neg_neg _).symm

variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] (h : B.Smooth)
theorem smooth_cl : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 1) ∞ cl (1/2) :=
  contMDiffOn_projIcc.contMDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))

include h in
theorem smooth_first (x : ℝ) : ContMDiffAt 𝓘(ℝ,Source) (cyl 2) ∞ B.sheet₁ (origin x) := by
  have a : ContDiff ℝ ∞ (fun v : Source => (v.1,v.2.2)) := by fun_prop
  have b : ContDiff ℝ ∞ (fun v : Source => v.2.1) := by fun_prop
  exact (h.surface.smooth.comp a.contMDiff).contMDiffAt.prodMk
    (smooth_cl.comp_of_eq b.contMDiff.contMDiffAt rfl)

include h in
theorem smooth_second (x : ℝ) : ContMDiffAt 𝓘(ℝ,Source) (cyl 2) ∞ B.sheet₂ (origin x) := by
  have a : ContDiff ℝ ∞ (fun v : Source => (v.1-1/2,-v.2.2)) := by fun_prop
  have b : ContDiff ℝ ∞ (fun v : Source => v.2.1) := by fun_prop
  exact (h.surface.smooth.comp a.contMDiff).contMDiffAt.prodMk
    (smooth_cl.comp_of_eq b.contMDiff.contMDiffAt rfl)

include h in
theorem smooth_target (x : ℝ) : ContMDiffAt 𝓘(ℝ,Target) (cyl 4) ∞ B.target (axis x) := by
  have a : ContDiff ℝ ∞ (fun v : Target => (v.1.1,v.1.2.2,v.2)) := by fun_prop
  have b : ContDiff ℝ ∞ (fun v : Target => v.1.2.1) := by fun_prop
  exact (h.space.smooth.comp a.contMDiff).contMDiffAt.prodMk
    (smooth_cl.comp_of_eq b.contMDiff.contMDiffAt rfl)

include h in
theorem target_onto (x : ℝ) : Function.Surjective
    (fun v : Target => (show Euc 4 × Euc 1 from mfderiv 𝓘(ℝ,Target) (cyl 4) B.target (axis x) v)) := by
  let z : FourSpace := (x,0,0,0)
  obtain ⟨q,hq,e,inv,_⟩ := h.space.inverse z
  let back : X × I → Target := fun y => (((q y.1).1,(y.2:ℝ),(q y.1).2.1),(q y.1).2.2)
  let y : X × I := (B.realSpace z,middle)
  have sm : ContMDiffAt (cyl 4) 𝓘(ℝ,Target) ∞ back y := by
    let undo : FourSpace × ℝ → Target := fun a => ((a.1.1,a.2,a.1.2.1),a.1.2.2)
    have su : ContDiff ℝ ∞ undo := by unfold undo; fun_prop
    have pre : ContMDiffAt (cyl 4) 𝓘(ℝ,FourSpace × ℝ) ∞ (fun v : X × I => (q v.1,(v.2:ℝ))) y :=
      (contMDiffAt_prod_module_iff _).mpr
        ⟨hq.comp y (f:=Prod.fst) contMDiffAt_fst,
          (contMDiff_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt⟩
    exact su.contMDiff.contMDiffAt.comp y pre
  have ht : back y = axis x := by unfold back y; simp only [e]; rfl
  apply Jet.surjective_section (B.smooth_target h x) sm ht
  filter_upwards [(continuous_fst.continuousAt (x:=y)).eventually inv] with a ha
  exact Prod.ext ha (by change projIcc 0 1 zero_le_one (a.2:ℝ) = a.2; simp)

end Patch
end SurfaceConcordance.Band

