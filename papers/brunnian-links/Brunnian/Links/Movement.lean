module

public import Brunnian.Geometry.Surgery
public import Brunnian.Geometry.Restriction
public import Mathlib.Topology.Compactness.Compact

/-!
# Moving a finite family of handles away from a forbidden subset

The classical input only concerns the given manifold. We extend the
compactly supported motion across a closed omitted set by the identity,
checking smoothness in both directions.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function

/-- Relative general position for freely homotopic circles in dimension
four, followed by isotopy extension and tubular neighborhood uniqueness.
Support is compact in the interior. The two normal framings may differ. -/
def CompactTubeMotion : Prop :=
  ∀ {ι : Type} [Finite ι] {X : Four} {u v : ι → V → V} {x : ι → X.π},
    Tubes handle X.pts u → Tubes handle X.pts v →
    (∀ i, Represents X (u i) (x i)) → (∀ i, Represents X (v i) (x i)) →
    ∃ g C, IsDiff g X.pts X.pts ∧ IsCompact C ∧ C ⊆ int4 X.pts ∧
      EqOn g id (X.pts \ C) ∧ ∀ i, g '' (u i '' handle) = v i '' handle ∧
        g '' (u i '' sphere 1) = v i '' sphere 1

variable {M R C X : Region} {g : V → V}

theorem smooth_supported (hX : X = M \ R) (hr : IsClosed R) (hc : IsClosed C)
    (hs : C ⊆ X) (hg : SmoothOn g X) (he : EqOn g id (M \ C)) : SmoothOn g M := by
  apply SmoothOn.of_local
  intro x hx
  by_cases h : x ∈ R
  · by_cases h' : x ∈ C
    · exact False.elim ((hX.le (hs h')).2 h)
    · exact ⟨Cᶜ, hc.isOpen_compl, h', (SmoothOn.id _).congr he⟩
  · exact ⟨Rᶜ, hr.isOpen_compl, h, hg.mono hX.ge⟩

/-- Extend a compactly supported diffeomorphism without any change on
its original domain. -/
theorem extend_supported (hX : X = M \ R) (hr : IsClosed R) (hc : IsCompact C)
    (hs : C ⊆ X) (hg : IsDiff g X X) (he : EqOn g id (X \ C)) :
    ∃ G, IsDiff G M M ∧ EqOn G g X ∧ EqOn G id (M \ C) := by
  classical
  obtain ⟨k, hk, hl, hri⟩ := hg.inverse_exists
  have hek : EqOn k id (X \ C) := by
    intro x hx
    exact (congrArg k (he hx).symm).trans (hl hx.1)
  let G := X.piecewise g id
  let K := X.piecewise k id
  have hsub := hX.le.trans sdiff_subset
  have hG : EqOn G g X := by intro x hx; simp [G, hx]
  have hK : EqOn K k X := by intro x hx; simp [K, hx]
  have hG' : EqOn G id (M \ C) := by
    intro x hx
    by_cases h : x ∈ X
    · exact (hG h).trans (he ⟨h, hx.2⟩)
    · simp [G, h]
  have hK' : EqOn K id (M \ C) := by
    intro x hx
    by_cases h : x ∈ X
    · exact (hK h).trans (hek ⟨h, hx.2⟩)
    · simp [K, h]
  have hm : MapsTo G M M := by
    intro x hx
    by_cases h : x ∈ X
    · rw [hG h]; exact hsub (hg.maps h)
    · simp [G, h, hx]
  refine ⟨G, ⟨⟨hm, smooth_supported hX hr hc.isClosed hs (hg.smooth.congr hG) hG',
    K, ?_, (smooth_supported hX hr hc.isClosed hs (hk.smooth.congr hK) hK').mono
      hm.image_subset⟩, ?_⟩, hG, hG'⟩
  · intro x _
    by_cases h : x ∈ X
    · rw [hG h, hK (hg.maps h), hl h]
    · simp [G, K, h]
  · intro x hx
    by_cases h : x ∈ X
    · exact ⟨k x, hsub (hk.maps h), (hG (hk.maps h)).trans (hri h)⟩
    · exact ⟨x, hx, by simp [G, h]⟩

section Family
variable {ι : Type} [Finite ι] {Y : Four} {u v : ι → V → V} {x : ι → Y.π}

theorem CompactTubeMotion.solids (P : CompactTubeMotion)
    (hu : Tubes handle Y.pts u) (hv : Tubes handle Y.pts v)
    (ru : ∀ i, Represents Y (u i) (x i)) (rv : ∀ i, Represents Y (v i) (x i)) :
    ∃ g C, IsDiff g Y.pts Y.pts ∧ IsCompact C ∧ C ⊆ int4 Y.pts ∧
      EqOn g id (Y.pts \ C) ∧ ∀ i, g '' (u i '' handle) = v i '' handle := by
  obtain ⟨g, C, hg, hc, hs, he, hm⟩ := P hu hv ru rv
  exact ⟨g, C, hg, hc, hs, he, fun i => (hm i).1⟩

end Family

theorem move_in_complement (P : CompactTubeMotion) {ι : Type} [Finite ι] {X : Four}
    {M R : Region} (hX : X.pts = M \ R) (hR : IsClosed R)
    {u v : ι → V → V} {x : ι → X.π} (hu : Tubes handle X.pts u) (hv : Tubes handle X.pts v)
    (ru : ∀ i, Represents X (u i) (x i)) (rv : ∀ i, Represents X (v i) (x i)) :
    ∃ g C, IsDiff g M M ∧ IsCompact C ∧ C ⊆ int4 X.pts ∧
      EqOn g id (M \ C) ∧ ∀ i, g '' (u i '' handle) = v i '' handle := by
  obtain ⟨g, C, hg, hc, hs, he, hm⟩ := P.solids hu hv ru rv
  obtain ⟨G, hG, hG', hG''⟩ := extend_supported hX hR hc (hs.trans inside_subset) hg he
  exact ⟨G, C, hG, hc, hs, hG'', fun i =>
    (image_congr (hG'.mono (hu.maps i).image_subset)).trans (hm i)⟩

end Brunnian

