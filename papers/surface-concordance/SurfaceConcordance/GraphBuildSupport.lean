import SurfaceConcordance.GraphBuildSeries
import SurfaceConcordance.GenericTracks
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples

/-! Extending the profile in real annulus and normal coordinates.
The extension is smooth across the entire accumulating family. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Topology Set Filter Geometric
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

abbrev Ang := UnitAddCircle
abbrev Model := Ang × ℝ × ℝ
def box : Set Model := univ ×ˢ Icc 0 (1/2:ℝ) ×ˢ Icc (-2:ℝ) 2
theorem box_compact : IsCompact box :=
  isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)

def patch (u : ℝ × ℝ) : ℝ := profile u.1 * Band.cutoff u.2
theorem patch_smooth : ContDiff ℝ ∞ patch :=
  (profile_smooth.comp contDiff_fst).mul (Band.cutoff_smooth.comp contDiff_snd)

theorem patch_zero (x : Model) (h : x ∉ box) : patch x.2 = 0 := by
  by_cases u : x.2.1 ∈ Icc 0 (1/2:ℝ)
  · have v : x.2.2 ∉ Icc (-2:ℝ) 2 := fun w => h ⟨mem_univ _,u,w⟩
    have l : 2 ≤ |x.2.2| := by
      rw [le_abs]
      by_cases h₂ : x.2.2 ≤ 2
      · right
        have := lt_of_not_ge (show ¬(-2:ℝ) ≤ x.2.2 from fun w => v ⟨w,h₂⟩)
        linarith
      · exact .inl (le_of_not_ge h₂)
    simp [patch,Band.cutoff_supported l]
  · simp [patch,profile_vanish (x:=x.2.1) (fun v => u (Ioo_subset_Icc_self v))]

variable {N : Type*} [TopologicalSpace N] (e : OpenPartialHomeomorph N Model)
def extend (p : N) : ℝ := if p ∈ e.source then patch (e p).2 else 0

theorem extend_bounds (p : N) : extend e p ∈ Icc 0 (height 0) := by
  unfold extend
  split_ifs
  · have a := profile_bounds (e p).2.1
    have b := Band.cutoff_range (e p).2.2
    exact ⟨mul_nonneg a.1 b.1,(mul_le_of_le_one_right a.1 b.2).trans a.2⟩
  · exact left_mem_Icc.mpr (height_pos 0).le

theorem extend_zero {p : N} (h : p ∉ e.symm '' box) : extend e p = 0 := by
  unfold extend
  split_ifs with hp
  · exact patch_zero _ (fun x => h ⟨e p,x,e.left_inv hp⟩)
  · rfl

theorem extend_plateau {p : N} (hp : p ∈ e.source) (n : ℕ)
    (h : (e p).2.1 ∈ flat (center n)) (hn : (e p).2.2 ∈ Icc (-1:ℝ) 1) :
    extend e p = height n := by
  rw [extend,if_pos hp,patch,profile_flat n h,Band.cutoff_flat _ hn,mul_one]

theorem extend_smooth [ChartedSpace (Euc 3) N] [T2Space N] (hb : box ⊆ e.target)
    (hs : ∀ p ∈ e.source, ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ × ℝ) ∞ (fun q => (e q).2) p) :
    ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (extend e) := by
  intro p
  by_cases hp : p ∈ e.source
  · apply (patch_smooth.contMDiff.contMDiffAt.comp p (hs p hp)).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    exact if_pos hq
  · have cl := (box_compact.image_of_continuousOn (e.continuousOn_symm.mono hb)).isClosed
    have ho : p ∉ e.symm '' box := by
      rintro ⟨z,hz,rfl⟩
      exact hp (e.map_target (hb hz))
    apply (contMDiff_const (c:=(0:ℝ))).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [cl.isOpen_compl.mem_nhds ho] with q hq
    exact extend_zero e hq

def angle : ℝ → Ang := fun x => x
def interval (n : ℕ) := angle '' zone (height n)
theorem interval_open (n : ℕ) : IsOpen (interval n) :=
  (AddCircle.isCoveringMap_coe (1:ℝ)).isOpenMap _ isOpen_Ioo

theorem height_interval {n : ℕ} {x : ℝ} (h : x ∈ zone (height n)) : x ∈ Ioo (0:ℝ) (1/4) :=
  ⟨by linarith [h.1,height_pos n],by linarith [h.2,height_bound n]⟩

theorem interval_disjoint : Pairwise (fun i j => Disjoint (interval i) (interval j)) := by
  intro i j h
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have ok {n t} (ht : t ∈ zone (height n)) : t ∈ Ico (0:ℝ) (0+1) :=
    ⟨(height_interval ht).1.le,by linarith [(height_interval ht).2]⟩
  have eq : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a:=0) (p:=1) (ok hy) (ok hx)).mp e
  exact Set.disjoint_left.mp (zones_disjoint height height_pos height_step h) hx (eq ▸ hy)

variable (f : C(N,ℝ))

def shift (s : ℝ) : (N × Ang) ≃ₜ (N × Ang) where
  toFun z := (z.1,z.2 - angle (s*f z.1))
  invFun z := (z.1,z.2 + angle (s*f z.1))
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by unfold angle; fun_prop
  continuous_invFun := by unfold angle; fun_prop

theorem shift_continuous : Continuous fun z : ℝ × (N × Ang) => shift f z.1 z.2 := by
  change Continuous fun z : ℝ × (N × Ang) => (z.2.1,z.2.2 - angle (z.1*f z.2.1))
  unfold angle
  fun_prop

theorem shift_initial (z : N × Ang) : shift f 0 z = z := by simp [shift,angle]

theorem shift_graph (p : N) : shift f 1 (p,angle (f p)) = (p,0) := by simp [shift]

theorem shift_fixed (p : N) (h : f p = 0) (s : ℝ) (u : Ang) : shift f s (p,u) = (p,u) := by
  simp [shift,h,angle]

def shiftLift (z : ℝ × (N × ℝ)) := (z.2.1,z.2.2 - z.1*f z.2.1)
theorem shift_lift (s : ℝ) (p : N) (u : ℝ) :
    shift f s (p,angle u) = (p,angle (shiftLift f (s,p,u)).2) :=
  Prod.ext rfl (AddCircle.coe_sub 1 u (s*f p)).symm

theorem shift_smooth [ChartedSpace (Euc 3) N] (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f) :
    ContMDiff (𝓘(ℝ,ℝ).prod ((𝓡 3).prod 𝓘(ℝ,ℝ))) ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞ (shiftLift f) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ => z.2.1 - z.1*z.2.2) := by fun_prop
  have h₁ : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) (𝓡 3) ∞ (fun z : N × ℝ => z.1) := contMDiff_fst
  refine (h₁.comp contMDiff_snd).prodMk ?_
  exact h.contMDiff.comp (contMDiff_fst.prodMk_space
    ((contMDiff_snd.comp contMDiff_snd).prodMk_space (hf.comp (h₁.comp contMDiff_snd))))

end SurfaceConcordance.GraphBuild

