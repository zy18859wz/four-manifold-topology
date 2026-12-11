import SurfaceConcordance.InsertRelative
/-! Arbitrary generic spheres. Nonimmersive points and the noncompact
identity-labelled locus create no extra components in the parity proof. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open Set Topology Geometric FamilyLocus FamilyParity SpatialCount CircleCount
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T]
    [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 3) ∞ T]

abbrev twoModel := (𝓡 3).prod (𝓡 3)

def Regular (b : C(T,X × I)) : Prop :=
  ContMDiff (𝓡 3) (cyl 4) ∞ b ∧ (∀ z, 0 < (b z).2 ∧ (b z).2 < 1) ∧
    ∀ z : OrderedDouble b, NormalSurjective twoModel (cyl 4)
      (b ∘ Prod.fst) (b ∘ Prod.snd) z.val

theorem paired_dimension : Module.finrank ℝ (Euc 3 × Euc 3) = Module.finrank ℝ (Euc 4 × Euc 1) + 1 := by
  simp [Module.finrank_prod,Euc]

variable [T2Space T] (b : C(T,X × I)) (h : Regular b)

include h in
theorem sphere_charts : Nonempty (ChartedSpace ℝ (UnorderedDouble b)) := by
  let U := {z : T × T | z.1 ≠ z.2}
  let Z := Coincidence (b ∘ Prod.fst) (b ∘ Prod.snd) U
  have ok : Nonempty (ChartedSpace ℝ Z) := External.transverse_curve twoModel (cyl 4)
    _ _ U (isOpen_ne_fun continuous_fst continuous_snd) (h.1.comp contMDiff_fst)
    (h.1.comp contMDiff_snd) paired_dimension fun z ne eq =>
      ⟨BoundarylessManifold.isInteriorPoint,cylInterior _ (h.2.1 _),h.2.2 ⟨z,ne,eq⟩⟩
  let _ := ok.some
  let e : Z ≃ₜ OrderedDouble b := (Homeomorph.refl _).subtype (fun _ => and_comm)
  let _ : ChartedSpace ℝ (OrderedDouble b) := e.chartedSpace
  exact ⟨OrderedDouble.isCoveringMap_forgetOrder.isLocalHomeomorph.chartedSpace Quotient.mk_surjective⟩

include h in
theorem sphere_lc [T2Space E] (L : C(T,E)) :
    LocallyConnectedSpace (Different b L) := by
  let U := {z : T × T | L z.1 ≠ L z.2}
  have ok : Nonempty (ChartedSpace ℝ (Different b L)) :=
    External.transverse_curve twoModel (cyl 4) (b ∘ Prod.fst) (b ∘ Prod.snd) U
      (isOpen_ne_fun (L.continuous.comp continuous_fst) (L.continuous.comp continuous_snd))
      (h.1.comp contMDiff_fst) (h.1.comp contMDiff_snd) paired_dimension fun z ne eq =>
        ⟨BoundarylessManifold.isInteriorPoint,cylInterior _ (h.2.1 _),
          h.2.2 ⟨z,fun e => ne (congrArg L e),eq⟩⟩
  let _ := ok.some
  exact ChartedSpace.locallyConnectedSpace ℝ _

variable [CompactSpace T] [T2Space X] [PathConnectedSpace E] (p : C(E,X)) (v : E)
    (hp : IsCoveringMap (p : E → X)) (L : C(T,E)) (proj : ∀ z, p (L z) = (b z).1)

def parity (h : Regular b) (hp : IsCoveringMap (p : E → X)) (proj : ∀ z, p (L z) = (b z).1) :
    ObstructionVector (pointedSubgroup p v) := by
  let _ := covered_hausdorff hp
  let _ := sphere_lc b h L
  exact qGeneric p v b L proj hp

include hp h in
theorem sphere_circle (D : Coordinate (pointedSubgroup p v))
    (k : LabelComponents (mapLabel p v b L proj) D) : Nonempty (componentSet k.val ≃ₜ Round) := by
  let _ := (sphere_charts b h).some
  exact component_circle_of_compact k.val (component_compact p v b L proj hp D k)

end SurfaceConcordance.Sphere
