import SurfaceConcordance.SevenExteriorTube
import SurfaceConcordance.SevenExteriorNormal
import SurfaceConcordance.SevenExteriorNull

/-! Puncture the actual transverse sphere. On the inverse image of a small
normal-coordinate circle the radial map has precisely the prescribed angular
coordinate. Contract the remaining base coordinate in its coordinate ball. -/
noncomputable section
namespace SurfaceConcordance.Exterior
open Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open Manifold Geometric Filter

theorem small_circle {P : Euc 2 → Prop} (p : ∀ᶠ x in 𝓝 (0 : Euc 2),P x) :
    ∃ a : ℝ,0 < a ∧ ∀ v : Rim2,P (a • v.val) ∧ a • v.val ≠ (0 : Euc 2) := by
  obtain ⟨ε,he,h⟩ := Metric.mem_nhds_iff.mp p
  have ha := half_pos he
  refine ⟨ε/2,ha,?_⟩
  intro v
  have norm : ‖(ε/2) • v.val‖ = ε/2 := by
    rw [norm_smul,norm_eq_of_mem_sphere,Real.norm_of_nonneg ha.le,mul_one]
  refine ⟨h ?_,fun eq => ha.ne' ?_⟩
  · rw [Metric.mem_ball,dist_zero_right,norm]
    exact half_lt_self he
  · rw [← norm,eq,norm_zero]

variable {S W : Type*} [TopologicalSpace S] [TopologicalSpace W]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) W]
  {f : C(S,W)} {T : Tube f} {s : S} (c : Coordinates f T.body T.π T.out s)
  (d : C(Round,W)) (t : Round)

def puncture (only : ∀ y,d y ∈ range f → y = t) :
    C(↥({t}ᶜ : Set Round),↥(range f)ᶜ) :=
  ⟨fun y => ⟨d y.val,fun eq => y.property (only _ eq)⟩,
    (d.continuous.comp continuous_subtype_val).subtype_mk _⟩

def Coordinates.center : C(Rim2,Outside T.body) :=
  ⟨fun v => sharedLeft (Outside T.body) T.body (c.rim (0,v)),
    (sharedLeft _ _).continuous.comp (c.rim.continuous.comp (continuous_const.prodMk continuous_id))⟩

/-- A small circle on the punctured sphere, followed by radial projection,
agrees with the true meridian up to a free homotopy in the exterior. -/
theorem punctured_homotopy
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sd : ContMDiff (𝓡 2) (𝓡 4) ∞ d)
    (meet : f s = d t) (only : ∀ y,d y ∈ range f → y = t)
    (reg : NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (f ∘ Prod.fst) (d ∘ Prod.snd) (s,t)) :
    ∃ Y : C(Rim2,↥({t}ᶜ : Set Round)),Function.Injective Y ∧
      c.center.Homotopic ((T.out.comp (puncture d t only)).comp Y) := by
  have rank := normal_surj f d s t meet sf sd reg c.n c.smooth c.core c.submersion
  have atzero : c.n (d t) = 0 := by rw [← meet]; exact c.core.eq_of_nhds
  have sn : ContMDiffAt (𝓡 4) (𝓡 2) ∞ c.n (d t) := by rw [← meet]; exact c.smooth
  obtain ⟨h,h0,ih⟩ := normal_inverse (c.n ∘ d) t (sn.comp t (sd t)) atzero rank
  have dh : Tendsto (d ∘ h) (𝓝 0) (𝓝 (f s)) := by
    rw [meet,← h0]
    exact (d.continuous.continuousAt.comp ih.self_of_nhds.1)
  obtain ⟨a,ha,good⟩ := small_circle (ih.and (dh.eventually (c.base_reg.and c.radial)))
  let u : Rim2 → Euc 2 := fun v => a • v.val
  have cu : Continuous u := (continuous_const (y:=a)).smul (continuous_subtype_val (p:=fun x : Euc 2 => x ∈ Metric.sphere 0 1))
  have ch : Continuous (h ∘ u) := continuous_iff_continuousAt.mpr
    fun v => (good v).1.1.1.comp (f:=u) (x:=v) cu.continuousAt
  have avoid (v : Rim2) : h (u v) ∈ ({t}ᶜ : Set Round) := by
    intro ht
    have eq : c.n (d (h (u v))) = u v := (good v).1.1.2
    rw [show h (u v) = t from ht,atzero] at eq
    exact (good v).2 eq.symm
  let Y : C(Rim2,↥({t}ᶜ : Set Round)) := ⟨fun v => ⟨_,avoid v⟩,ch.subtype_mk _⟩
  have cy : Continuous (d ∘ h ∘ u) := d.continuous.comp ch
  let F : Rim2 → Euc 2 := c.base ∘ d ∘ h ∘ u
  have cf : Continuous F := continuous_iff_continuousAt.mpr
    fun v => (good v).1.2.1.comp (f:=d ∘ h ∘ u) (x:=v) cy.continuousAt
  refine ⟨Y,?_,⟨⟨⟨fun p => sharedLeft (Outside T.body) T.body
      (c.rim (p.1.val • F p.2,p.2)),?_⟩,?_,?_⟩⟩⟩
  · intro x y hxy
    have h' : u x = u y := (good x).1.1.2.symm.trans
      ((congrArg (fun z : ↥({t}ᶜ : Set Round) => c.n (d z.val)) hxy).trans (good y).1.1.2)
    exact Subtype.ext (smul_right_injective _ ha.ne' h')
  · exact (sharedLeft _ _).continuous.comp (c.rim.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).smul (cf.comp continuous_snd)).prodMk
        continuous_snd))
  · intro v
    change sharedLeft _ _ (c.rim ((0:ℝ) • F v,v)) = sharedLeft _ _ (c.rim (0,v))
    rw [zero_smul]
  · intro v
    change sharedLeft _ _ (c.rim ((1:ℝ) • F v,v)) = T.out (puncture d t only (Y v))
    rw [one_smul]
    exact ((good v).1.2.2 (puncture d t only (Y v)).property v a ha (good v).1.1.2).symm

end SurfaceConcordance.Exterior
