module

public import Brunnian.Partner.Annulus
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel

/-!
# Openness in the coordinate subspace

The inverse function theorem applies because the derivative of the local
smooth inverse is a left inverse of the derivative. Extend a coordinate
map by the identity on the remaining coordinates. This permits a single
argument for all dimensions in the fixed Euclidean model.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function Filter Topology
open scoped ContDiff

variable {U X Y : Region} {f : V → V} {n : ℕ}

/-- An embedding on an open set in the ambient Euclidean space is open. -/
theorem ambient_open (h : IsEmb f U Y) (ho : IsOpen U) : IsOpen (f '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨W,hw,hxW,p,hp,ep⟩ := h.smooth x hx
  obtain ⟨g,lg,hg⟩ := h.inverse
  obtain ⟨Z,hz,hxZ,q,hq,eq⟩ := hg (f x) (mem_image_of_mem _ hx)
  have hu := ho.mem_nhds hx
  have e : f =ᶠ[𝓝 x] p := by
    filter_upwards [hu,hw.mem_nhds hxW] with y hy hw using ep ⟨hy,hw⟩
  have hf := (hp.contDiffAt (hw.mem_nhds hxW)).congr_of_eventuallyEq e
  have hq' := hq.contDiffAt (hz.mem_nhds hxZ)
  have eg : id =ᶠ[𝓝 x] q ∘ f := by
    filter_upwards [hu,hf.continuousAt.preimage_mem_nhds (hz.mem_nhds hxZ)] with y hy hyz
    exact (lg hy).symm.trans (eq ⟨mem_image_of_mem _ hy,hyz⟩)
  have df := hf.hasStrictFDerivAt_fderiv (by simp)
  have dq := hq'.hasStrictFDerivAt_fderiv (by simp)
  have de := ((dq.hasFDerivAt.comp x df.hasFDerivAt).congr_of_eventuallyEq eg).unique
    (hasFDerivAt_id (𝕜 := ℝ) x)
  have inv : LeftInverse (fderiv ℝ q (f x)) (fderiv ℝ f x) := fun z =>
    DFunLike.congr_fun de z
  have surj : (fderiv ℝ f x).toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inv.injective)
  rw [← df.map_nhds_eq_of_surj surj]
  exact image_mem_map hu

def selectPlane (n : ℕ) (x : V) : V := fun i => if i.val < n then x i else 0

theorem selectPlane_smooth (n : ℕ) : ContDiff ℝ ∞ (selectPlane n) := by
  apply contDiff_pi.mpr
  intro i
  unfold selectPlane
  split_ifs <;> fun_prop

theorem selectPlane_mem (n : ℕ) (x : V) : selectPlane n x ∈ plane n := by
  intro i hi
  simp [selectPlane,not_lt.mpr hi]

theorem selectPlane_eq {x : V} (hx : x ∈ plane n) : selectPlane n x = x := by
  funext i
  by_cases h : i.val < n
  · simp [selectPlane,h]
  · simp [selectPlane,h,hx i (le_of_not_gt h)]

def padded (n : ℕ) (f : V → V) (x : V) : V := f (selectPlane n x) + (x - selectPlane n x)

theorem select_padded {x : V} (h : f (selectPlane n x) ∈ plane n) :
    selectPlane n (padded n f x) = f (selectPlane n x) := by
  funext i
  by_cases hi : i.val < n
  · simp [selectPlane,padded,hi]
  · exact (show selectPlane n (padded n f x) i = 0 by simp [selectPlane,hi]).trans
      (h i (le_of_not_gt hi)).symm

theorem smooth_pad (h : SmoothOn f X) : SmoothOn (padded n f) (selectPlane n ⁻¹' X) := by
  have hs := selectPlane_smooth n
  have hf := h.comp (SmoothOn.of_contDiff hs) (show
    MapsTo (selectPlane n) (selectPlane n ⁻¹' X) X from fun _ hx => hx)
  intro x hx
  obtain ⟨W,hw,hwx,g,hg,e⟩ := hf x hx
  refine ⟨W,hw,hwx,_,hg.add (contDiff_id.sub hs).contDiffOn,?_⟩
  exact fun y hy => congrArg (fun v => v + (y - selectPlane n y)) (e hy)

theorem padded_emb (h : IsEmb f X (plane n)) :
    IsEmb (padded n f) (selectPlane n ⁻¹' X) univ := by
  obtain ⟨g,lg,hg⟩ := h.inverse
  refine ⟨mapsTo_univ _ _,smooth_pad h.smooth,padded n g,?_,(smooth_pad hg).mono ?_⟩
  · intro x hx
    change g (selectPlane n (padded n f x)) + (padded n f x - selectPlane n (padded n f x)) = x
    rw [select_padded (h.maps hx),lg hx,padded]
    abel
  · rintro _ ⟨x,hx,rfl⟩
    change selectPlane n (padded n f x) ∈ f '' X
    rw [select_padded (h.maps hx)]
    exact mem_image_of_mem _ hx

theorem plane_open (h : IsEmb f (plane n ∩ U) (plane n)) (hu : IsOpen U) :
    ∃ W : Region, IsOpen W ∧ f '' (plane n ∩ U) = plane n ∩ W := by
  have e : selectPlane n ⁻¹' (plane n ∩ U) = selectPlane n ⁻¹' U := by
    ext x
    exact ⟨fun hx => hx.2,fun hx => ⟨selectPlane_mem _ _,hx⟩⟩
  have hs : IsOpen (selectPlane n ⁻¹' (plane n ∩ U)) := by
    rw [e]
    exact hu.preimage (selectPlane_smooth n).continuous
  refine ⟨_,ambient_open (padded_emb h) hs,?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨h.maps hx,x,?_,?_⟩
    · rw [mem_preimage,selectPlane_eq hx.1]; exact hx
    · simp [padded,selectPlane_eq hx.1]
  · rintro ⟨hy,x,hx,rfl⟩
    exact ⟨_,hx,(select_padded (h.maps hx)).symm.trans (selectPlane_eq hy)⟩

end Brunnian.Partner

