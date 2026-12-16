module

public import Brunnian.StandardSphere.Coordinates
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Comparing Mathlib smoothness with ambient smooth extension

The projection to the coordinate plane followed by normalization is
a smooth retraction on an open neighborhood of the sphere. It extends
germs of maps to normed spaces, including germs along arbitrary subsets
of a round sphere.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardSphere
open Appendix Set Function Topology TopologicalSpace Manifold
open scoped ContDiff Manifold

variable {n m : ℕ}

theorem point_smooth (n : ℕ) : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ (@point n) := by
  let _ : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  exact (pad (n+1)).contDiff.contMDiff.comp contMDiff_coe_sphere

section Into

variable {G H M : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ G H} [IsManifold I ∞ M] {f : M → S n}

theorem into_sphere (h : ContMDiff I 𝓘(ℝ, E (n+1)) ∞ (Subtype.val ∘ f)) :
    ContMDiff I (𝓡 n) ∞ f := by
  let _ : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  exact h.codRestrict_sphere (fun x => (f x).property)

theorem into_iff (hn : n < 10) :
    ContMDiff I (𝓡 n) ∞ f ↔ ContMDiff I 𝓘(ℝ, V) ∞ (point ∘ f) := by
  refine ⟨fun h => (point_smooth n).comp h,fun h => into_sphere ?_⟩
  have e : Subtype.val ∘ f = trim hn ∘ point ∘ f := funext fun x => (trim_point hn (f x)).symm
  rw [e]
  exact (trim hn).contDiff.contMDiff.comp h

theorem into_sphere_on {U : Set M} (hu : IsOpen U)
    (h : ContMDiffOn I 𝓘(ℝ, E (n+1)) ∞ (Subtype.val ∘ f) U) :
    ContMDiffOn I (𝓡 n) ∞ f U := by
  let W : Opens M := ⟨U,hu⟩
  have k : ContMDiff I (𝓡 n) ∞ (fun x : W => f x.val) := by
    apply into_sphere
    intro x
    exact (contMDiffAt_subtype_iff (U := W) (f := Subtype.val ∘ f)).mpr
      (h.contMDiffAt (hu.mem_nhds x.property))
  intro x hx
  exact ((contMDiffAt_subtype_iff (U := W) (f := f)).mp (k ⟨x,hx⟩)).contMDiffWithinAt

end Into

/-- The open set where the projection can be normalized. -/
def radialDomain (hn : n < 10) : Region := {x | trim hn x ≠ 0}

theorem radial_open (hn : n < 10) : IsOpen (radialDomain hn) :=
  isOpen_ne_fun (trim hn).continuous continuous_const

theorem point_radial (hn : n < 10) (x : S n) : point x ∈ radialDomain hn := by
  change trim hn (point x) ≠ 0
  rw [trim_point]
  exact ne_zero_of_mem_unit_sphere x

/-- The value outside the retraction domain is arbitrary. -/
def radial (hn : n < 10) (base : S n) (x : V) : S n :=
  if h : trim hn x ≠ 0 then
    ⟨NormedSpace.normalize (trim hn x),by
      rw [Metric.mem_sphere,dist_zero_right,NormedSpace.norm_normalize h]⟩
  else base

@[simp] theorem radial_point (hn : n < 10) (base x : S n) : radial hn base (point x) = x := by
  apply Subtype.ext
  rw [radial,dite_eq_left (show trim hn (point x) ≠ 0 from point_radial hn x)]
  change NormedSpace.normalize (trim hn (point x)) = x.val
  rw [trim_point,NormedSpace.normalize_eq_self_of_norm_eq_one (by simp)]

theorem radial_smooth (hn : n < 10) (base : S n) :
    ContMDiffOn 𝓘(ℝ, V) (𝓡 n) ∞ (radial hn base) (radialDomain hn) := by
  apply into_sphere_on (radial_open hn)
  have h : ContDiffOn ℝ ∞ (trim hn) (radialDomain hn) := (trim hn).contDiff.contDiffOn
  have k := ((ContDiffOn.norm ℝ h (fun _ hx => hx)).inv
    (fun _ hx => norm_ne_zero_iff.mpr hx)).smul h
  refine k.contMDiffOn.congr ?_
  intro x hx
  rw [comp_apply,radial,dite_eq_left (show trim hn x ≠ 0 from hx)]
  rfl

section Germs

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : V → F}

/-- Local extension on the round sphere itself along a possibly nonopen set. -/
def GermSmooth (a : V → F) (D : Set (S n)) : Prop :=
  ∀ x ∈ D, ∃ U : Set (S n), IsOpen U ∧ x ∈ U ∧
    ∃ g : S n → F, ContMDiffOn (𝓡 n) 𝓘(ℝ, F) ∞ g U ∧ EqOn (a ∘ point) g (D ∩ U)

theorem germs_iff (hn : n < 10) (D : Set (S n)) :
    GermSmooth a D ↔ SmoothOn a (point '' D) := by
  constructor
  · intro h
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨U,hu,xu,g,hg,eg⟩ := h x hx
    have hr := radial_smooth hn x
    refine ⟨radialDomain hn ∩ radial hn x ⁻¹' U,
      hr.continuousOn.isOpen_inter_preimage (radial_open hn) hu,
      ⟨point_radial hn x,by simpa using xu⟩,g ∘ radial hn x,
      (hg.comp (hr.mono inter_subset_left) inter_subset_right).contDiffOn,?_⟩
    rintro _ ⟨⟨y,hy,rfl⟩,_,hyU⟩
    rw [comp_apply,radial_point]
    exact eg ⟨hy,by simpa using hyU⟩
  · intro h x hx
    obtain ⟨U,hu,xu,g,hg,eg⟩ := h _ (mem_image_of_mem _ hx)
    refine ⟨point ⁻¹' U,hu.preimage (point_embedding hn).continuous,xu,g ∘ point,
      hg.contMDiffOn.comp (point_smooth n).contMDiffOn Subset.rfl,?_⟩
    intro y hy
    exact eg ⟨mem_image_of_mem _ hy.1,hy.2⟩

theorem smoothOn_iff (hn : n < 10) :
    SmoothOn a (sphere n) ↔ ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ (a ∘ @point n) := by
  rw [← full hn,← image_univ,← germs_iff hn]
  constructor
  · intro h x
    obtain ⟨U,hu,xu,g,hg,eg⟩ := h x trivial
    rw [univ_inter] at eg
    exact (hg.congr eg).contMDiffAt (hu.mem_nhds xu)
  · intro h x _
    exact ⟨univ,isOpen_univ,trivial,a ∘ point,h.contMDiffOn,fun _ _ => rfl⟩

end Germs

/-- The prescribed ambient representative of a map of spheres is locally
smoothly extendible exactly when the map is smooth for Mathlib's atlases. -/
theorem smooth_iff (hn : n < 10) (hm : m < 10) {f : S n → S m} {a : V → V}
    (h : ∀ x, a (point x) = point (f x)) :
    ContMDiff (𝓡 n) (𝓡 m) ∞ f ↔ SmoothOn a (sphere n) := by
  rw [into_iff hm,smoothOn_iff hn,show a ∘ point = point ∘ f from funext h]

end Brunnian.StandardSphere
