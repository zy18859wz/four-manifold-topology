import SurfaceConcordance.HomotopyInvariance
import SurfaceConcordance.SmoothInterior

/-! The parameterized track takes values in a smooth open manifold X.
All label paths, base paths, subgroups, covering maps and lifts here are
taken in the ambient space W. The comparison only needs that the map
X → W is continuous and injective. In particular the access path may
visit the boundary of W. -/
noncomputable section
namespace SurfaceConcordance
open Topology
open scoped Manifold ContDiff
variable {S X W E : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [TopologicalSpace W] [TopologicalSpace E] {f g : C(S,X)}
  (i : C(X,W)) (hi : Function.Injective i)

def Track.intoAmbient (A : Track f g) : Track (i.comp f) (i.comp g) where
  map := ⟨fun z => (i (A.map z).1,(A.map z).2),
    (i.continuous.comp A.map.continuous.fst).prodMk A.map.continuous.snd⟩
  bottom := A.bottom.mono fun _ h z => congrArg (fun w : X × I => (i w.1,w.2)) (h z)
  top := A.top.mono fun _ h z => congrArg (fun w : X × I => (i w.1,w.2)) (h z)
  interior := A.interior

namespace Geometric
include hi in
theorem intoAmbient_eq_iff (A : Track f g) (u w : S × I) :
    (A.intoAmbient i).map u = (A.intoAmbient i).map w ↔ A.map u = A.map w :=
  ⟨fun e => Prod.ext (hi (congrArg Prod.fst e)) (congrArg (fun z : W × I => z.2) e),
    fun e => congrArg (fun w : X × I => (i w.1,w.2)) e⟩

/-- The ordered incidences are literally the same subset of the deleted square. -/
def orderedIntoAmbient (A : Track f g) :
    OrderedDouble A.map ≃ₜ OrderedDouble (A.intoAmbient i).map :=
  (Homeomorph.refl ((S × I) × (S × I))).subtype
    (fun z => and_congr_right fun _ => (intoAmbient_eq_iff i hi A z.1 z.2).symm)

include hi in
theorem different_intoAmbient (A : Track f g) (L : C(S × I,E)) :
    SpatialCount.Different (A.intoAmbient i).map L = SpatialCount.Different A.map L :=
  Set.ext fun _ => and_congr (intoAmbient_eq_iff i hi A _ _) Iff.rfl

variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]

include hi in
theorem ambient_different_lc [T2Space E] (A : Track f g) (L : C(S × I,E))
    (fi : Function.Injective f) (gi : Function.Injective g) (reg : Generic A) :
    LocallyConnectedSpace (SpatialCount.Different (A.intoAmbient i).map L) := by
  rw [different_intoAmbient i hi]
  exact different_lc A L fi gi reg

variable [T2Space S] [CompactSpace S] [T2Space W] [PathConnectedSpace E]

include hi in
theorem ambient_circle (A : Track f g) (p : C(E,W)) (v : E) (L : C(S × I,E))
    (hL : ∀ z, p (L z) = ((A.intoAmbient i).map z).1)
    (hp : IsCoveringMap (p : E → W)) (fi : Function.Injective f)
    (gi : Function.Injective g) (reg : Generic A) (D : Coordinate (pointedSubgroup p v))
    (k : FamilyParity.LabelComponents (SpatialCount.mapLabel p v (A.intoAmbient i).map L hL) D) :
    Nonempty (CircleCount.componentSet k.val ≃ₜ FamilyParity.Round) := by
  letI := (ordered_charts A fi gi reg).some
  letI : ChartedSpace ℝ (OrderedDouble (A.intoAmbient i).map) :=
    (orderedIntoAmbient i hi A).chartedSpace
  letI : ChartedSpace ℝ (UnorderedDouble (A.intoAmbient i).map) :=
    OrderedDouble.isCoveringMap_forgetOrder.isLocalHomeomorph.chartedSpace Quotient.mk_surjective
  exact component_circle_of_compact k.val
    (component_compact p v (A.intoAmbient i).map L hL hp D k)

def qLiftInAmbient (A : Track f g) (p : C(E,W)) (v : E) (hp : IsCoveringMap (p : E → W))
    (F : C(S,E)) (hf : (p : E → W) ∘ F = i.comp f) (fi : Function.Injective f)
    (gi : Function.Injective g) (reg : Generic A) : ObstructionVector (pointedSubgroup p v) := by
  let L := (A.intoAmbient i).liftFrom p hp F hf
  letI := covered_hausdorff hp
  letI := ambient_different_lc i hi A L fi gi reg
  exact SpatialCount.qGeneric p v (A.intoAmbient i).map L
    ((A.intoAmbient i).liftFrom_projects p hp F hf) hp

theorem qLift_family_inAmbient [LocallyPathConnectedSpace W]
    (T : I → Track f g) (reg : GenericFamily T) (p : C(E,W)) (v : E)
    (hp : IsCoveringMap (p : E → W)) (F : C(S,E)) (hf : (p : E → W) ∘ F = i.comp f)
    (fi : Function.Injective f) (gi : Function.Injective g) :
    qLiftInAmbient i hi (T 0) p v hp F hf fi gi reg.2.1 =
    qLiftInAmbient i hi (T 1) p v hp F hf fi gi reg.2.2.1 := by
  let U := fun r => (T r).intoAmbient i
  let a : C(I × (S × I),W × I) := ⟨fun z => (U z.1).map z.2,
    (i.continuous.comp reg.1.continuous.fst).prodMk reg.1.continuous.snd⟩
  let L := Track.familyLift p hp F hf U a.continuous
  have hL (w) : p (L w) = (a w).1 := Track.familyLift_projects p hp F hf U a.continuous w
  letI := covered_hausdorff hp
  letI : LocallyConnectedSpace (SpatialCount.Different (FamilyLocus.slice a 0) (FamilyLocus.slice L 0)) :=
    ambient_different_lc i hi (T 0) _ fi gi reg.2.1
  letI : LocallyConnectedSpace (SpatialCount.Different (FamilyLocus.slice a 1) (FamilyLocus.slice L 1)) :=
    ambient_different_lc i hi (T 1) _ fi gi reg.2.2.1
  have eq : FamilyLocus.different a L = FamilyLocus.different (totalMap T reg) L :=
    Set.ext fun z => and_congr (intoAmbient_eq_iff i hi (T z.1) z.2.1 z.2.2) Iff.rfl
  have man : FamilyParity.SurfaceBoundary (FamilyLocus.different a L)
      {z | z.val.1 = 0 ∨ z.val.1 = 1} := by
    rw [eq]
    exact surface T reg fi gi L
  exact FamilyParity.qGeneric_eq FamilyParity.surfaceFundamentalClass p v hp a L hL man
    (fun D k => ambient_circle i hi (T 0) p v (FamilyLocus.slice L 0) (fun w => hL (0,w))
      hp fi gi reg.2.1 D k)
    (fun D k => ambient_circle i hi (T 1) p v (FamilyLocus.slice L 1) (fun w => hL (1,w))
      hp fi gi reg.2.2.1 D k)

variable [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]

theorem qLift_relEnds_inAmbient [LocallyPathConnectedSpace W] (A B : Track f g)
    (p : C(E,W)) (v : E) (hp : IsCoveringMap (p : E → W)) (F : C(S,E))
    (hf : (p : E → W) ∘ F = i.comp f) (fi : Function.Injective f) (gi : Function.Injective g)
    (regA : Generic A) (regB : Generic B) (h : RelEnds A B) :
    qLiftInAmbient i hi A p v hp F hf fi gi regA =
    qLiftInAmbient i hi B p v hp F hf fi gi regB := by
  obtain ⟨T,rfl,rfl,gen⟩ := generic_relEnds_family A B regA regB fi gi h
  exact qLift_family_inAmbient i hi T gen p v hp F hf fi gi

variable {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ (Euc 4) H)
  [ChartedSpace H W] [ConnectedSpace W] [ConnectedSpace S]

/-- The subgroup is calculated in the full ambient fundamental group,
based by precisely the prescribed path in W. -/
def qInAmbient (A : Track f g) (v : S) {w : W} (accessPath : Path w (i (f v)))
    (fi : Function.Injective f) (gi : Function.Injective g) (reg : Generic A) :
    ObstructionVector (surfaceImage (i.comp f) v accessPath) := by
  let C := (chart_subgroupCover J w (surfaceImage (i.comp f) v accessPath)).some
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  exact C.vectorEquiv (qLiftInAmbient i hi A C.projection C.point C.covering
    (C.preferred (i.comp f) v accessPath) (C.preferred_spec (i.comp f) v accessPath).2.1 fi gi reg)

theorem q_relEnds_inAmbient (A B : Track f g) (v : S) {w : W}
    (accessPath : Path w (i (f v))) (fi : Function.Injective f) (gi : Function.Injective g)
    (regA : Generic A) (regB : Generic B) (h : RelEnds A B) :
    qInAmbient i hi J A v accessPath fi gi regA =
    qInAmbient i hi J B v accessPath fi gi regB := by
  let C := (chart_subgroupCover J w (surfaceImage (i.comp f) v accessPath)).some
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  letI := chart_locallyPathConnected (M:=W) J
  exact congrArg C.vectorEquiv (qLift_relEnds_inAmbient i hi A B C.projection C.point C.covering
    (C.preferred (i.comp f) v accessPath) (C.preferred_spec (i.comp f) v accessPath).2.1
    fi gi regA regB h)
end Geometric
end SurfaceConcordance


namespace SurfaceConcordance.Geometric
open SmoothInterior
open scoped Manifold ContDiff
variable {S W H : Type*} [TopologicalSpace S] [TopologicalSpace H] [TopologicalSpace W]
    (J : ModelWithCorners ℝ (Euc 4) H) [ChartedSpace H W] [IsManifold J ∞ W]
    [ChartedSpace (Euc 2) S] {f g : C(S,space J W)}

/-- Genericity in the induced smooth structure on the actual interior. -/
def InteriorGeneric (A : Track f g) : Prop :=
  letI := euclidean J W
  Generic A

variable [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ConnectedSpace W] [T2Space W]

def qInterior (A : Track f g) (v : S) {x : space J W} (accessPath : Path x.val (f v).val)
    (fi : Function.Injective f) (gi : Function.Injective g) (reg : InteriorGeneric J A) :
    ObstructionVector (surfaceImage ((inclusion J W).comp f) v accessPath) := by
  letI := euclidean J W
  letI := manifold J W
  exact qInAmbient (inclusion J W) (openEmbedding J W).injective J A v accessPath fi gi reg

/-- Section 2 for a connected smooth spatial four-manifold, possibly with
boundary. The tracks and the entire relative homotopy are interior-valued.
The access path and pointed subgroup cover belong to the full ambient W. -/
theorem q_relEnds_interior [SecondCountableTopology W] [SecondCountableTopology S]
    (A B : Track f g) (v : S) {x : space J W} (accessPath : Path x.val (f v).val)
    (fi : Function.Injective f) (gi : Function.Injective g)
    (regA : InteriorGeneric J A) (regB : InteriorGeneric J B) (h : RelEnds A B) :
    qInterior J A v accessPath fi gi regA = qInterior J B v accessPath fi gi regB := by
  letI := euclidean J W
  letI := manifold J W
  exact q_relEnds_inAmbient (inclusion J W) (openEmbedding J W).injective J
    A B v accessPath fi gi regA regB h

end SurfaceConcordance.Geometric
