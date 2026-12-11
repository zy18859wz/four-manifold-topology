import SurfaceConcordance.GenericTracks
import SurfaceConcordance.FamilyLocusCharts

/-! The bordism on the ordered nonidentity locus is a consequence of a
differential transversality condition on the synchronized family. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology
open scoped Manifold ContDiff
namespace Geometric
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    {f g : C(S,X)} (T : I → Track f g)
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
abbrev leftMap (z : I × (S × I) × (S × I)) := (T z.1).map z.2.1
abbrev rightMap (z : I × (S × I) × (S × I)) := (T z.1).map z.2.2

/-- Transversality in the interior includes the parameter derivative. On both
parameter faces it is transversality of the endpoint track itself. -/
def GenericFamily : Prop :=
  ContMDiff ((𝓡∂ 1).prod (cyl 2)) (cyl 4) ∞ (fun a : I × (S × I) => (T a.1).map a.2) ∧
  Generic (T 0) ∧ Generic (T 1) ∧
  ∀ z : I × (S × I) × (S × I), z.2.1 ≠ z.2.2 → leftMap T z = rightMap T z →
    0 < z.1 → z.1 < 1 → NormalSurjective familyModel (cyl 4) (leftMap T) (rightMap T) z

def totalMap (reg : GenericFamily T) : C(I × (S × I),X × I) :=
  ⟨_,reg.1.continuous⟩

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
theorem surface [T2Space E] (reg : GenericFamily T) (fi : Function.Injective f)
    (gi : Function.Injective g) (L : C(I × (S × I),E)) :
    FamilyParity.SurfaceBoundary (FamilyLocus.different (totalMap T reg) L)
      {z | z.val.1 = 0 ∨ z.val.1 = 1} := by
  let U := {z : I × (S × I) × (S × I) | L (z.1,z.2.1) ≠ L (z.1,z.2.2)}
  have hu : IsOpen U := isOpen_ne_fun
    (L.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    (L.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  apply External.transverse_surface pairModel (cyl 4) (leftMap T) (rightMap T) U hu
    (reg.1.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)))
    (reg.1.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))) dimension
  · intro z ne eq
    exact double_interiors (T z.1) fi gi (fun h => ne (congrArg (fun u => L (z.1,u)) h)) eq
  · intro z ne eq lo hi
    exact reg.2.2.2 z (fun h => ne (congrArg (fun u => L (z.1,u)) h)) eq lo hi
  · intro z ne eq face
    have e : z.2.1 ≠ z.2.2 := fun h => ne (congrArg (fun u => L (z.1,u)) h)
    have gen : Generic (T z.1) := face.elim (fun hr => hr ▸ reg.2.1) (fun hr => hr ▸ reg.2.2.1)
    exact gen.2 ⟨z.2,e,eq⟩
end Geometric
end SurfaceConcordance
