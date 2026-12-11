import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic

/-! Continuous tracks, including non-level-preserving ones. X is the spatial
target (take the interior for a manifold with boundary). -/

namespace SurfaceConcordance
open Filter Set
open scoped Topology
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
abbrev I := unitInterval

structure Track (F₀ F₁ : C(S,X)) where
  map : C(S × I, X × I)
  bottom : ∀ᶠ t in 𝓝 (0 : I), ∀ z, map (z,t) = (F₀ z,t)
  top : ∀ᶠ t in 𝓝 (1 : I), ∀ z, map (z,t) = (F₁ z,t)
  interior : ∀ z t, 0 < t → t < 1 → 0 < (map (z,t)).2 ∧ (map (z,t)).2 < 1

namespace Track
variable {F₀ F₁ : C(S,X)} (A : Track F₀ F₁)

def interpolate (r : I) (u : S × I) : X × I :=
  ((A.map u).1, Set.Icc.convexComb (A.map u).2 u.2 r)

theorem continuous_interpolate : Continuous (fun v : I × (S × I) => A.interpolate v.1 v.2) := by
  apply Continuous.prodMk
  · exact continuous_fst.comp (A.map.continuous.comp continuous_snd)
  · apply Continuous.subtype_mk
    change Continuous (fun v : I × (S × I) =>
      (1 - (v.1 : ℝ)) * ((A.map v.2).2 : ℝ) + (v.1 : ℝ) * (v.2.2 : ℝ))
    fun_prop

/-- A single collar works throughout the deformation. -/
theorem interpolate_bottom :
    ∀ᶠ t in 𝓝 (0 : I), ∀ r z, A.interpolate r (z,t) = (F₀ z,t) := by
  filter_upwards [A.bottom] with t ht
  intro r z
  simp [interpolate, ht z]

theorem interpolate_top :
    ∀ᶠ t in 𝓝 (1 : I), ∀ r z, A.interpolate r (z,t) = (F₁ z,t) := by
  filter_upwards [A.top] with t ht
  intro r z
  simp [interpolate, ht z]

def deform (r : I) : Track F₀ F₁ where
  map := ⟨A.interpolate r, A.continuous_interpolate.comp (continuous_const.prodMk continuous_id)⟩
  bottom := A.interpolate_bottom.mono fun _ ht => ht r
  top := A.interpolate_top.mono fun _ ht => ht r
  interior := by
    intro z t h₀ h₁
    obtain ⟨h₀', h₁'⟩ := A.interior z t h₀ h₁
    change 0 < Set.Icc.convexComb _ _ _ ∧ Set.Icc.convexComb _ _ _ < 1
    rcases le_total (A.map (z,t)).2 t with h | h
    · exact ⟨lt_of_lt_of_le h₀' (Set.Icc.le_convexComb h r),
        lt_of_le_of_lt (Set.Icc.convexComb_le h r) h₁⟩
    · rw [← Set.Icc.convexComb_symm t (A.map (z,t)).2 r]
      exact ⟨lt_of_lt_of_le h₀ (Set.Icc.le_convexComb h _),
        lt_of_le_of_lt (Set.Icc.convexComb_le h _) h₁'⟩

@[simp] theorem deform_zero (u : S × I) : (A.deform 0).map u = A.map u := by
  simp [deform, interpolate]

@[simp] theorem deform_one (u : S × I) : (A.deform 1).map u = ((A.map u).1,u.2) := by
  simp [deform, interpolate]

end Track
end SurfaceConcordance
