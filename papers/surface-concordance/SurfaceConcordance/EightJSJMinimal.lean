import SurfaceConcordance.EightJSJStandard

/-! Verification of every hypothesis in the JSJ criterion for our two
embedded tori. Both exceptions for the piece fibrations are excluded. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance piece_compact : CompactSpace ↥(range piece) :=
  isCompact_iff_compactSpace.mp (isCompact_range piece.continuous)
local instance connP : ConnectedSpace ↥(range piece) :=
  isConnected_iff_connectedSpace.mp piece_connected.isConnected
local instance connK : ConnectedSpace ↥other :=
  isConnected_iff_connectedSpace.mp other_connected.isConnected

theorem bodies :
    OrientedBody ↥(range piece) (Subtype.val ⁻¹' other) ∧
    OrientedBody ↥other (Subtype.val ⁻¹' range piece) :=
  External.bicollar_regions double_oriented two_regions

theorem outer_regular (x : ↥(range piece)) : FiberAt outerSpin.orbitRel x 1 := by
  have h := External.raymond_slices bodies.1 outerSpin ⟨onOuter false (0,0),outer_free _⟩ x
  rw [if_neg (fun e => Band.half_ne_zero (outer_free _ _ e))] at h
  exact h

def special (x : ↥other) : Prop :=
  ∃ (i : Bool × Bool) (t : Cycle),innerSpin.act (t,singular i) = x

theorem inner_multiplicity (x : ↥other) :
    FiberAt innerSpin.orbitRel x (if special x then 2 else 1) := by
  have eq : innerSpin.act (Band.half,x) = x ↔ special x := by
    rw [inner_stabilizer]
    simp [Band.half_ne_zero,special]
  have h := External.raymond_slices bodies.2 innerSpin
    ⟨onInner false (0,0),inner_rim_free _ _⟩ x
  simpa only [eq] using h

theorem outer_seifert : Seifert outerSpin.orbitRel := fun x => ⟨_,outer_regular x⟩
theorem inner_seifert : Seifert innerSpin.orbitRel := fun x => ⟨_,inner_multiplicity x⟩

theorem outer_not_product : ¬ Nonempty (↥(range piece) ≃ₜ (Tor × I)) := by
  rintro ⟨e⟩
  obtain ⟨f⟩ := (External.torus_interval_seifert e _ outer_seifert).1
  obtain ⟨g⟩ := outer_base
  exact one_ne_zero (External.punctured_genus_annulus outside_genus (g.trans f))

theorem inner_not_product : ¬ Nonempty (↥other ≃ₜ (Tor × I)) := by
  rintro ⟨e⟩
  have eq := (External.torus_interval_seifert e _ inner_seifert).2
    _ _ (inner_multiplicity (singular (false,false)))
  have sing : special (singular (false,false)) := ⟨_,0,innerSpin.zero _⟩
  simp [sing] at eq

theorem coordinate_fibers : CoordinateFibers cut outerSpin.orbitRel innerSpin.orbitRel := by
  intro i
  refine ⟨onOuter i,onInner i,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · rintro ⟨x,u⟩ ⟨y,v⟩
    constructor
    · rintro ⟨a,h⟩
      change x = y
      exact congrArg Prod.fst (cut_unique ((outer_slope i x u a).symm.trans (congrArg Subtype.val h))).2
    · change x = y → _
      rintro rfl
      refine ⟨v-u,Subtype.ext ((outer_slope i x u (v-u)).trans ?_)⟩
      change cut i (x,u+(v-u)) = cut i (x,v)
      rw [add_sub_cancel]
  · rintro ⟨x,u⟩ ⟨y,v⟩
    constructor
    · rintro ⟨a,h⟩
      change u = v
      exact congrArg Prod.snd (cut_unique ((inner_slope i x u a).symm.trans (congrArg Subtype.val h))).2
    · change u = v → _
      rintro rfl
      refine ⟨y-x,Subtype.ext ((inner_slope i x u (y-x)).trans ?_)⟩
      change cut i (x+(y-x),u) = cut i (y,u)
      rw [add_sub_cancel]

theorem jsj : IsJSJ cut := by
  refine ⟨admissible_of_two two_regions incompressible outer_seifert inner_seifert,?_⟩
  exact External.afw_card_bound double_oriented double_aspherical two_regions incompressible
    (by decide) outer_not_product inner_not_product outer_seifert inner_seifert coordinate_fibers

end SurfaceConcordance.GraphBuild.Cut
