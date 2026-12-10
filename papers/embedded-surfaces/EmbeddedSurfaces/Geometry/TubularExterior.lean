import EmbeddedSurfaces.Geometry.Targets
import EmbeddedSurfaces.Topology.BoundaryNaturality

/-! The open complement and the compact radius-one exterior of an actual
framed product neighbourhood. The inclusion has an explicit deformation
inverse, including continuity at the outer edge of the open chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
namespace EmbeddedSurfaces.Geometry
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : S → X}

structure ProductTube (f : S → X) where
  chart : OpenPartialHomeomorph (S × ℂ) X
  full : chart.source = univ
  zero : ∀ s, chart (s,0) = f s

namespace ProductTube
variable (T : ProductTube f)

private theorem src (x : S × ℂ) : x ∈ T.chart.source := T.full ▸ mem_univ x
theorem continuous_chart : Continuous T.chart := continuousOn_univ.mp (T.full ▸ T.chart.continuousOn)

private theorem outside {s : S} {z : ℂ} (hz : z ≠ 0) : T.chart (s,z) ∉ range f := by
  rintro ⟨t,h⟩
  rw [← T.zero t] at h
  exact hz (congrArg Prod.snd (T.chart.injOn (T.src _) (T.src _) h)).symm

def boundary : C(S × Circle,OpenComplement f) :=
  ⟨fun x => ⟨T.chart (x.1,x.2.val),T.outside x.2.coe_ne_zero⟩,
    (T.continuous_chart.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

def interior := T.chart '' {x : S × ℂ | ‖x.2‖ < 1}
def closedTube := T.chart '' {x : S × ℂ | ‖x.2‖ ≤ 1}
def exterior := (T.interior)ᶜ
theorem interior_open : IsOpen T.interior := (T.chart.isOpenEmbedding T.full).isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)

theorem exterior_compact [CompactSpace X] : IsCompact T.exterior := T.interior_open.isClosed_compl.isCompact

private theorem in_complement {x : X} (h : x ∈ T.exterior) : x ∉ range f := by
  rintro ⟨s,rfl⟩
  exact h ⟨(s,0),by change ‖(0:ℂ)‖ < 1; simp,T.zero s⟩

def includeExterior : C(T.exterior,OpenComplement f) :=
  ⟨fun x => ⟨x.val,T.in_complement x.property⟩,continuous_subtype_val.subtype_mk _⟩

private theorem closed [CompactSpace S] [T2Space X] : IsClosed T.closedTube := by
  apply IsCompact.isClosed
  apply IsCompact.image _ T.continuous_chart
  exact isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1) |>.of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) (fun x hx => ⟨mem_univ _,by simpa [Metric.mem_closedBall] using hx⟩)

private def radial (t : unitInterval) (z : ℂ) := (1 + t.val * (max ‖z‖ 1 / ‖z‖ - 1)) • z

private theorem radial_ne (t : unitInterval) {z : ℂ} (hz : z ≠ 0) : radial t z ≠ 0 := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h : 1 ≤ max ‖z‖ 1 / ‖z‖ := (one_le_div hp).mpr (le_max_left ..)
  exact smul_ne_zero (show (1 : ℝ) + t.val * (max ‖z‖ 1 / ‖z‖ - 1) ≠ 0 by linarith [mul_nonneg t.property.1 (sub_nonneg.mpr h)]) hz

private theorem radial_fixed (t : unitInterval) {z : ℂ} (hz : 1 ≤ ‖z‖) : radial t z = z := by
  have h : ‖z‖ ≠ 0 := (zero_lt_one.trans_le hz).ne'
  simp [radial,max_eq_left hz,div_self h]

private theorem local_ne (x : OpenComplement f) (hx : x.val ∈ T.chart.target) : (T.chart.symm x.val).2 ≠ 0 := by
  intro h
  apply x.property
  refine ⟨(T.chart.symm x.val).1,?_⟩
  rw [← T.zero,← h]
  exact T.chart.right_inv hx

private def move (t : unitInterval) (x : OpenComplement f) : OpenComplement f := by
  classical
  exact if hx : x.val ∈ T.chart.target then
    ⟨T.chart ((T.chart.symm x.val).1,radial t (T.chart.symm x.val).2),T.outside (radial_ne t (T.local_ne x hx))⟩
    else x

private theorem move_chart (t : unitInterval) (x : OpenComplement f) (hx : x.val ∈ T.chart.target) :
    (T.move t x).val = T.chart ((T.chart.symm x.val).1,radial t (T.chart.symm x.val).2) := by simp [move,hx]

theorem fixes_exterior (t : unitInterval) (x : OpenComplement f) (hx : x.val ∈ T.exterior) :
    T.move t x = x := by
  by_cases hc : x.val ∈ T.chart.target
  · have hr : 1 ≤ ‖(T.chart.symm x.val).2‖ := by
      by_contra! h
      exact hx ⟨T.chart.symm x.val,h,T.chart.right_inv hc⟩
    apply Subtype.ext
    rw [T.move_chart _ _ hc,radial_fixed _ hr]; exact T.chart.right_inv hc
  · simp [move,hc]

private theorem move_cont [CompactSpace S] [T2Space X] :
    Continuous (fun u : unitInterval × OpenComplement f => T.move u.1 u.2) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro u
  have cont : Continuous (fun u : unitInterval × OpenComplement f => u.2.val) := continuous_subtype_val.comp continuous_snd
  by_cases h : u.2.val ∈ T.chart.target
  · have e := (T.chart.symm.continuousOn.continuousAt (T.chart.open_target.mem_nhds h)).comp (x := u) cont.continuousAt
    have ne := norm_ne_zero_iff.mpr (T.local_ne u.2 h)
    have hrad : ContinuousAt (fun x : unitInterval × OpenComplement f => radial x.1 (T.chart.symm x.2.val).2) u := by
      unfold radial
      exact (continuousAt_const.add ((continuous_subtype_val.comp continuous_fst).continuousAt.mul
        (((e.snd.norm.max continuousAt_const).div e.snd.norm ne).sub continuousAt_const))).smul e.snd
    apply (T.continuous_chart.continuousAt.comp (e.fst.prodMk hrad)).congr_of_eventuallyEq
    filter_upwards [cont.continuousAt (T.chart.open_target.mem_nhds h)] with w hw
    exact T.move_chart w.1 w.2 hw
  · have h' : u.2.val ∉ T.closedTube := by
      rintro ⟨x,_,he⟩
      exact h (he ▸ T.chart.map_source (T.src x))
    apply cont.continuousAt.congr_of_eventuallyEq
    filter_upwards [cont.continuousAt (T.closed.isOpen_compl.mem_nhds h')] with w hw
    exact congrArg Subtype.val (T.fixes_exterior w.1 w.2 (fun ⟨v,hv,he⟩ => hw ⟨v,(show ‖v.2‖ < 1 from hv).le,he⟩))

private theorem final_mem (x : OpenComplement f) : (T.move 1 x).val ∈ T.exterior := by
  rintro ⟨v,hv,e⟩
  by_cases hc : x.val ∈ T.chart.target
  · rw [T.move_chart _ _ hc] at e
    have hh := congrArg Prod.snd (T.chart.injOn (T.src _) (T.src _) e)
    have hp : 0 < ‖(T.chart.symm x.val).2‖ := norm_pos_iff.mpr (T.local_ne _ hc)
    change ‖v.2‖ < 1 at hv
    rw [hh] at hv
    simp [radial,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hp,
      abs_of_nonneg (le_max_left _ _ |>.trans' hp.le),hp.ne'] at hv
  · have he : T.move 1 x = x := by simp [move,hc]
    rw [he] at e
    exact hc (e ▸ T.chart.map_source (T.src v))

variable [CompactSpace S] [T2Space X]

def retract : C(OpenComplement f,T.exterior) :=
  ⟨fun x => ⟨(T.move 1 x).val,T.final_mem x⟩,
    (continuous_subtype_val.comp (T.move_cont.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩

/-- The homotopy equivalence has as its forward map the inclusion. -/
def exteriorEquiv : ContinuousMap.HomotopyEquiv T.exterior (OpenComplement f) where
  toFun := T.includeExterior
  invFun := T.retract
  left_inv := by
    suffices T.retract.comp T.includeExterior = ContinuousMap.id _ by rw [this]
    apply ContinuousMap.ext; intro x; apply Subtype.ext
    exact congrArg (Subtype.val : OpenComplement f → X) (T.fixes_exterior 1 (T.includeExterior x) x.property)
  right_inv := by
    symm
    exact ⟨{ toFun := fun v => T.move v.1 v.2
             continuous_toFun := T.move_cont
             map_zero_left := fun x => by
               apply Subtype.ext
               by_cases h : x.val ∈ T.chart.target
               · rw [T.move_chart _ _ h]; simpa [radial] using T.chart.right_inv h
               · simp [move,h]
             map_one_left := fun _ => rfl }⟩

end ProductTube
end EmbeddedSurfaces.Geometry
