import SurfaceConcordance.GenericTracks

/-! Euclidean charts on the actual open interior of a manifold with
corners. The transition maps are restrictions of the original extended
coordinate changes. No smooth structure on the interior is postulated. -/
noncomputable section
namespace SurfaceConcordance.SmoothInterior
open Topology Set
open scoped Manifold ContDiff
variable {R H : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [TopologicalSpace H]
  (J : ModelWithCorners ℝ R H)

/-- Restrict the model itself to its open interior. -/
def model : OpenPartialHomeomorph H R where
  toFun := J
  invFun := J.symm
  source := J ⁻¹' interior (range J)
  target := interior (range J)
  map_source' := fun _ h => h
  map_target' := by
    intro x h
    change J (J.symm x) ∈ interior (range J)
    rwa [J.right_inv (interior_subset h)]
  left_inv' := fun x _ => J.left_inv x
  right_inv' := fun _ h => J.right_inv (interior_subset h)
  continuousOn_toFun := J.continuous.continuousOn
  continuousOn_invFun := J.continuous_symm.continuousOn
  open_source := isOpen_interior.preimage J.continuous
  open_target := isOpen_interior

variable (U : Type*) [TopologicalSpace U] [ChartedSpace H U] [BoundarylessManifold J U]

def charts : ChartedSpace R U where
  atlas := Set.range (fun x : U => (chartAt H x).trans (model J))
  chartAt x := (chartAt H x).trans (model J)
  mem_chart_source x := ⟨mem_chart_source H x,show J.IsInteriorPoint x from
    BoundarylessManifold.isInteriorPoint⟩
  chart_mem_atlas x := ⟨x,rfl⟩

theorem smooth [IsManifold J ∞ U] :
    letI := charts J U
    IsManifold 𝓘(ℝ,R) ∞ U := by
  letI := charts J U
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  have hd := J.contDiffOn_extendCoordChange
    (IsManifold.chart_mem_maximalAtlas (n:=∞) x) (IsManifold.chart_mem_maximalAtlas y)
  apply hd.mono
  intro z hz
  rw [J.extendCoordChange_source,J.image_eq]
  exact ⟨⟨hz.1.1.2,hz.1.2.1⟩,interior_subset hz.1.1.1⟩

variable (W : Type*) [TopologicalSpace W] [ChartedSpace H W] [IsManifold J ∞ W]

/-- The actual interior, endowed first with mathlib's inherited open-subset charts. -/
def space : TopologicalSpace.Opens W :=
  ⟨J.interior W,J.isOpen_interior (n:=∞) (by simp)⟩

theorem boundaryless : BoundarylessManifold J (space J W) :=
  ⟨fun {x} => J.isInteriorPoint_iff_isInteriorPoint_val.mpr x.property⟩

def euclidean : ChartedSpace R (space J W) := by
  letI := boundaryless J W
  exact charts J (space J W)

theorem manifold :
    letI := euclidean J W
    IsManifold 𝓘(ℝ,R) ∞ (space J W) := by
  letI := boundaryless J W
  exact smooth J (space J W)

def inclusion : C(space J W,W) := ⟨Subtype.val,continuous_subtype_val⟩

theorem openEmbedding : IsOpenEmbedding (inclusion J W) :=
  (space J W).isOpen.isOpenEmbedding_subtypeVal

end SurfaceConcordance.SmoothInterior
