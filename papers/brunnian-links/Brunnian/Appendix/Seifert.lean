module

public import Brunnian.Appendix.Geometry
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Determinant

/-!
# Boundary links

A compact smooth Seifert manifold with boundary is written as a regular sublevel
in a smooth open extension. The value-one level is its actual boundary. A collar
continued a little past the boundary and a defining function give this model
for the ordinary definition. Orientability uses positive chart transitions,
following the oriented atlas in Niu's *Surface concordance* formalization.
-/

@[expose] public section

noncomputable section

namespace Brunnian.Appendix

open Set Manifold Metric
open scoped Manifold ContDiff

/-- An oriented smooth atlas. Only a covering subatlas of the maximal atlas
must have positive transition determinants. -/
def Orientable (k : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E k) M] : Prop :=
  ∃ A : Set (OpenPartialHomeomorph M (E k)), A ⊆ IsManifold.maximalAtlas (𝓡 k) ∞ M ∧
    (∀ x, ∃ a ∈ A, x ∈ a.source) ∧
    ∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ a.source, x ∈ b.source →
      0 < LinearMap.det (fderiv ℝ (b ∘ a.symm) (a x)).toLinearMap

theorem euclidean_orientable (k : ℕ) : Orientable k (E k) := by
  refine ⟨{OpenPartialHomeomorph.refl (E k)}, ?_, ?_, ?_⟩
  · rintro a (rfl : a = _)
    exact IsManifold.chart_mem_maximalAtlas (0 : E k)
  · exact fun x => ⟨_, rfl, mem_univ x⟩
  · rintro a (rfl : a = _) b (rfl : b = _) x _ _
    change 0 < LinearMap.det (fderiv ℝ (id : E k → E k) x).toLinearMap
    rw [fderiv_id]
    change 0 < LinearMap.det (LinearMap.id : E k →ₗ[ℝ] E k)
    rw [LinearMap.det_id]
    exact zero_lt_one

/-- An oriented compact connected smooth hypersurface with boundary in the
round sphere. The embedding on the open extension specifies the smooth germ at
every point of the boundary. -/
structure Seifert (n : ℕ) where
  M : Type
  [topology : TopologicalSpace M]
  [hausdorff : T2Space M]
  [countable : SecondCountableTopology M]
  [charts : ChartedSpace (E (n + 1)) M]
  [manifold : IsManifold (𝓡 (n + 1)) ∞ M]
  orientable : Orientable (n + 1) M
  f : M → S (n + 2)
  embedded : IsSmoothEmbedding (𝓡 (n + 1)) (𝓡 (n + 2)) ∞ f
  height : M → ℝ
  smooth : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ height
  regular : ∀ x, height x = 1 → Function.Surjective (mvfderiv (𝓡 (n + 1)) height x)
  compact : IsCompact {x | height x ≤ 1}
  connected : IsConnected {x | height x ≤ 1}

variable {n m : ℕ}

def Seifert.carrier (V : Seifert n) := V.f '' {x | V.height x ≤ 1}

def Seifert.boundary (V : Seifert n) := V.f '' {x | V.height x = 1}

def Link.IsBoundaryLink (L : Link n m) : Prop :=
  ∃ V : Fin m → Seifert n,
    (Pairwise fun i j => Disjoint (V i).carrier (V j).carrier) ∧
    ∀ i, (V i).boundary = L.component i

theorem ball_sublevel (k : ℕ) :
    {x : E k | ‖x‖ ^ 2 ≤ 1} = closedBall 0 1 := by
  ext x
  simp only [mem_ofPred_eq, mem_closedBall, dist_zero_right]
  simp

theorem sphere_level (k : ℕ) :
    {x : E k | ‖x‖ ^ 2 = 1} = sphere 0 1 := by
  ext x
  simp only [mem_ofPred_eq, mem_sphere, dist_zero_right]
  simpa using (sq_eq_sq₀ (norm_nonneg x) (zero_le_one : (0 : ℝ) ≤ 1))

theorem sphere_regular {k : ℕ} (x : E k) (hx : ‖x‖ ^ 2 = 1) :
    Function.Surjective (mvfderiv (𝓡 k) (fun z : E k => ‖z‖ ^ 2) x) := by
  intro y
  refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm ((y / 2) • x), ?_⟩
  simp [mvfderiv_eq_fderiv, two_smul, hx]
  rw [one_add_one_eq_two, div_mul_cancel₀ _ (by norm_num)]

def Seifert.disk {f : E (n + 1) → S (n + 2)}
    (hf : IsSmoothEmbedding (𝓡 (n + 1)) (𝓡 (n + 2)) ∞ f) : Seifert n where
  M := E (n + 1)
  orientable := euclidean_orientable _
  f := f
  embedded := hf
  height x := ‖x‖ ^ 2
  smooth := (contDiff_norm_sq ℝ).contMDiff
  regular := sphere_regular
  compact := by rw [ball_sublevel]; exact isCompact_closedBall _ _
  connected := by rw [ball_sublevel]; exact isConnected_closedBall zero_le_one

/-- A family of disjoint spanning disks gives disjoint Seifert manifolds,
including the orientability and regular boundary requirements. -/
theorem Link.IsUnlink.boundary {L : Link n m} (h : L.IsUnlink) : L.IsBoundaryLink := by
  obtain ⟨f, hf, hd, hb⟩ := h
  refine ⟨fun i => Seifert.disk (hf i), ?_, ?_⟩
  · simpa only [Seifert.carrier, Seifert.disk, ball_sublevel] using hd
  · simpa only [Seifert.boundary, Seifert.disk, sphere_level] using hb

end Brunnian.Appendix

