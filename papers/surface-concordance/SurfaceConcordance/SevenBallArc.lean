import SurfaceConcordance.SevenBallUniform

/-! Connectivity of the broad arc and the vertical circle at the attachment point. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Set Filter Topology Geometric Manifold Exterior Sum.Glue
open scoped Manifold ContDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold

open Band Separation

theorem other_arc : IsConnected closedArcᶜ := by
  have e : closedArcᶜ = angle '' Ioo (1/4:ℝ) (3/4) := by
    ext z
    constructor
    · intro hz
      let t := AddCircle.equivIco (1:ℝ) (-1/4) z
      have eq : angle t.val = z := AddCircle.coe_equivIco
      have lt : (1/4:ℝ) < t.val := lt_of_not_ge fun h =>
        hz ⟨t.val,⟨t.property.1,h⟩,eq⟩
      exact ⟨t.val,⟨lt,by linarith [t.property.2]⟩,eq⟩
    · rintro ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
      have e' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=1)
        (show v ∈ Ico (-1/4:ℝ) (-1/4+1) from ⟨hv.1,by linarith [hv.2]⟩)
        (show u ∈ Ico (-1/4:ℝ) (-1/4+1) from ⟨by linarith [hu.1],by linarith [hu.2]⟩)).mp eq
      linarith [hu.1,hv.2]
  rw [e]
  exact (isConnected_Ioo (by norm_num : (1/4:ℝ)<3/4)).image angle
    (AddCircle.isCoveringMap_coe (1:ℝ)).continuous.continuousOn

variable {P : Type} [TopologicalSpace P] [ConnectedSpace P]

def leftPassage (p : P) : Set (P × Ang) :=
  (univ ×ˢ closedArcᶜ) ∪ ({p} ×ˢ univ)

theorem left_connected (p : P) : IsConnected (leftPassage p) :=
  IsConnected.union ⟨(p,half),⟨mem_univ _,half_off⟩,⟨rfl,mem_univ _⟩⟩
    (isConnected_univ.prod other_arc) (isConnected_singleton.prod isConnected_univ)

theorem right_connected (b : Round) : IsConnected ((univ : Set Round) ×ˢ {b}ᶜ) := by
  letI := Exterior.punctured b
  letI := round_connected
  exact isConnected_univ.prod (isConnected_iff_connectedSpace.mpr inferInstance)

end SurfaceConcordance.GraphBuild.Stabilize
