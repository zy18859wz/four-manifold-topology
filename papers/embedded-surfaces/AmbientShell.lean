import AmbientBallGroup
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-! A compact concentric subball contains the inserted surface. The common
outer shell is a genuine punctured four-space. -/
noncomputable section
open Set Function Topology Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000
namespace EmbeddedSurfaces.Geometry.Rim.History.AmbientShell
open AmbientBallInsertion RimIncidence
abbrev E := Puncture.Four

/-- Translation of the radial coordinate by a nonnegative number is a
homeomorphism from punctured four-space to the exterior of a closed ball. -/
def expand (r : ℝ) (hr : 0≤r) : ({0}ᶜ : Set E) ≃ₜ {y : E // r<‖y‖} := by
  let norm' (z : ({0}ᶜ : Set E)) : 0<‖z.val‖ := norm_pos_iff.mpr z.property
  let f (z : ({0}ᶜ : Set E)) := ((‖z.val‖+r)/‖z.val‖) • z.val
  let g (z : {y : E // r<‖y‖}) := ((‖z.val‖-r)/‖z.val‖) • z.val
  have fn (z : ({0}ᶜ : Set E)) : ‖f z‖ = ‖z.val‖+r := by
    dsimp [f]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (add_pos_of_pos_of_nonneg (norm' _) hr) (norm' _))]
    field_simp [(norm' z).ne']
  have gn (z : {y : E // r<‖y‖}) : ‖g z‖ = ‖z.val‖-r := by
    dsimp [g]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (sub_pos.mpr z.property) (hr.trans_lt z.property))]
    field_simp [(hr.trans_lt z.property).ne']
  let F (z : ({0}ᶜ : Set E)) : {y : E // r<‖y‖} := ⟨f z,by rw [fn]; linarith [norm' z]⟩
  let G (z : {y : E // r<‖y‖}) : ({0}ᶜ : Set E) := ⟨g z,norm_pos_iff.mp (gn z ▸ sub_pos.mpr z.property)⟩
  refine ⟨⟨F,G,?_,?_⟩,?_,?_⟩
  · intro z
    apply Subtype.ext
    change ((‖f z‖-r)/‖f z‖) • (((‖z.val‖+r)/‖z.val‖) • z.val) = _
    rw [fn,smul_smul]
    convert one_smul ℝ z.val using 2
    field_simp [(norm' z).ne',(add_pos_of_pos_of_nonneg (norm' z) hr).ne']; ring
  · intro z
    apply Subtype.ext
    change ((‖g z‖+r)/‖g z‖) • (((‖z.val‖-r)/‖z.val‖) • z.val) = _
    rw [gn,smul_smul]
    convert one_smul ℝ z.val using 2
    field_simp [(hr.trans_lt z.property).ne',(sub_pos.mpr z.property).ne']; ring
  · apply Continuous.subtype_mk
    exact ((continuous_subtype_val.norm.add continuous_const).div continuous_subtype_val.norm (fun z=>(norm' z).ne')).smul continuous_subtype_val
  · apply Continuous.subtype_mk
    exact ((continuous_subtype_val.norm.sub continuous_const).div continuous_subtype_val.norm (fun z : {y : E // r<‖y‖}=>(hr.trans_lt z.property).ne')).smul continuous_subtype_val

variable {S : ClosedOriented 2} {o : Orientation 4 (StandardSphere 4)}
variable (B : Embedded S (Sphere o)) (q : S.carrier) (X : ClosedOriented 4) (x : X.carrier)

private def linear : Euclid 4 ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq
  (by simp [E,Puncture.Four,Puncture.Three,Euclid,Module.finrank_prod])

def coordinates : E ≃ₜ ball X x := by
  let d := (changeAmbient B q X x).toOpenPartialHomeomorph
  let c := Rim.puncture (pole B q) linear
  have ct : c.target=univ := Rim.puncture_target _ _
  have matched : c.source=d.source := by ext p; rw [Rim.puncture_source]; exact (in_source B q X x p).symm
  have matched' : d.target=ball X x := Set.ext (in_target B q X x)
  exact (((((Homeomorph.Set.univ E).symm.trans (Homeomorph.setCongr ct.symm)).trans c.toHomeomorphSourceTarget.symm).trans
    (Homeomorph.setCongr matched)).trans d.toHomeomorphSourceTarget).trans (Homeomorph.setCongr matched')

include B q in
theorem ball_open : IsOpen (ball X x) := by
  have e : (changeAmbient B q X x).target=ball X x := Set.ext (in_target B q X x)
  exact e ▸ (changeAmbient B q X x).open_target

def place : C(E,X.carrier) := ⟨fun z=>(coordinates B q X x z).val,continuous_subtype_val.comp (coordinates B q X x).continuous⟩

def outer (r : ℝ) : Set X.carrier := ((place B q X x) '' Metric.closedBall 0 r)ᶜ

theorem outer_open (r : ℝ) : IsOpen (outer B q X x r) :=
  ((isCompact_closedBall (0:E) r).image (place B q X x).continuous).isClosed.isOpen_compl

theorem cover (r : ℝ) : ball X x ∪ outer B q X x r = univ := by
  apply eq_univ_of_forall; intro z
  by_cases h : z∈outer B q X x r
  · exact Or.inr h
  · have h' : z∈(place B q X x) '' Metric.closedBall 0 r := not_not.mp h
    obtain ⟨v,_,rfl⟩:=h'; exact Or.inl (coordinates B q X x v).property

private theorem bound {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (f : C(Y,E)) :
    ∃ r : ℝ, 0<r ∧ ∀ y, ‖f y‖≤r := by
  obtain ⟨m,hm⟩ := (isCompact_range (continuous_norm.comp f.continuous)).bddAbove
  exact ⟨|m|+1,by positivity,fun y=>(hm ⟨y,rfl⟩).trans ((le_abs_self m).trans (le_add_of_nonneg_right zero_le_one))⟩

theorem inside : ∃ r : ℝ,0<r ∧ ∀ s : S.carrier,(insert B q X x).parametrization s∉outer B q X x r := by
  let f : C(S.carrier,ball X x) := ⟨fun s=>⟨(insert B q X x).parametrization s,in_ball B q X x s⟩,
    (insert B q X x).embedded.isEmbedding.continuous.subtype_mk (in_ball B q X x)⟩
  let c := coordinates B q X x
  let lift : C(S.carrier,E) := ⟨fun s=>c.symm (f s),c.symm.continuous.comp f.continuous⟩
  obtain ⟨r,hr,le⟩ := bound lift
  refine ⟨r,hr,fun s h=>h ⟨lift s,?_,congrArg Subtype.val (c.apply_symm_apply (f s))⟩⟩
  exact Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (le s))

def overlap (r : ℝ) : ↥(ball X x ∩ outer B q X x r) ≃ₜ {v : E // r<‖v‖} := by
  let c:=coordinates B q X x
  have mem (y : ball X x) : y.val∈outer B q X x r ↔ r<‖c.symm y‖ := by
    constructor
    · intro h
      by_contra! le
      exact h ⟨c.symm y,by simpa [Metric.mem_closedBall] using le,congrArg Subtype.val (c.apply_symm_apply y)⟩
    · intro h
      rintro ⟨v,hv,hit⟩
      have e : c v = y := Subtype.ext hit
      have le : ‖v‖≤r := by simpa [Metric.mem_closedBall] using hv
      rw [←e,c.symm_apply_apply] at h
      exact h.not_ge le
  let E' : ↥(ball X x ∩ outer B q X x r) ≃ₜ {y : ball X x // y.val∈outer B q X x r} :=
    { toFun z := ⟨⟨z.val,z.property.1⟩,z.property.2⟩
      invFun z := ⟨z.val.val,z.val.property,z.property⟩
      left_inv _ := rfl, right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact E'.trans (c.symm.subtype (p:=fun y=>y.val∈outer B q X x r) (q:=fun z=>r<‖z‖) mem)

theorem shell_simplyConnected (r : ℝ) (hr : 0≤r) : SimplyConnectedSpace ↥(ball X x ∩ outer B q X x r) := by
  letI := Puncture.affine
  exact ((overlap B q X x r).trans (expand r hr).symm).toHomotopyEquiv.simplyConnectedSpace

end EmbeddedSurfaces.Geometry.Rim.History.AmbientShell
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientShell.inside
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientShell.shell_simplyConnected
