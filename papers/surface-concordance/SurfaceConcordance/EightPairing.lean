import SurfaceConcordance.EightClass
import SurfaceConcordance.EightAspherical
noncomputable section
namespace SurfaceConcordance.SingularTwo
open SignLine FamilyParity Set
open scoped Classical
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {B : Type*} [TopologicalSpace B]

open CircleCount FamilyLocus Topology
variable {M Y G : Type*} [TopologicalSpace M] [T2Space M] [Group G] {H : Subgroup G}
    {A : M → Y} (d : OrderedDouble A → Label H) (D : Coordinate H)

def locusInclusion : C(locus d D,UnorderedDouble A) := ⟨Subtype.val,continuous_subtype_val⟩

/-- In particular, no singular circle is counted twice. Empty loci use
the empty family. The pairing is in the singular groups of C_D itself. -/
def Evaluates (r : ZMod 2) : Prop :=
  ∃ (_ : Fintype (LabelComponents d D)) (c : LabelComponents d D → C(Round,locus d D)),
    Function.Bijective (fun z : LabelComponents d D × Round => c z.1 z.2) ∧
    (∀ k,range ((locusInclusion d D).comp (c k)) = componentSet k.val) ∧
    r = pairing (circuitClass c) (wOne (locusInclusion d D))

theorem characteristic [Finite (Crossed A H d)] [Finite (LabelComponents d D)]
    (sw : ∀ q,d q.swap = reverseLabel H (d q)) (lc : IsLocallyConstant d)
    (circ : ∀ k : LabelComponents d D,Nonempty (componentSet k.val ≃ₜ Round)) :
    Evaluates d D (genericVector d D) := by
  letI := Fintype.ofFinite (LabelComponents d D)
  let c (k : LabelComponents d D) : C(Round,locus d D) :=
    ⟨fun x => ⟨FamilyParity.trace d D circ k x,labelled_subset d D k ((circ k).some.symm x).property⟩,
      (FamilyParity.trace d D circ k).continuous.subtype_mk _⟩
  have inj : Function.Injective (fun z : LabelComponents d D × Round => c z.1 z.2) :=
    fun _ _ h => trace_injective d D circ (congrArg Subtype.val h)
  have ran (k) : range ((locusInclusion d D).comp (c k)) = componentSet k.val :=
    trace_range d D circ k
  refine ⟨inferInstance,c,⟨inj,?_⟩,ran,?_⟩
  · intro u
    obtain ⟨k,h⟩ := covers_locus d D sw lc u
    obtain ⟨x,e⟩ := (show u.val ∈ range ((locusInclusion d D).comp (c k)) by rwa [ran])
    exact ⟨(k,x),Subtype.ext e⟩
  · rw [pairing_wOne]
    exact coordinate_w1 d D circ _ (fun k x y e =>
      congrArg Prod.snd (inj (a₁:=(k,x)) (a₂:=(k,y)) (Subtype.ext e))) ran

end SurfaceConcordance.SingularTwo

namespace SurfaceConcordance.Geometric
open SingularTwo CircleCount FamilyParity SpatialCount SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
variable {S X W E : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [TopologicalSpace W] [TopologicalSpace E] [PathConnectedSpace E]
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X] [T2Space S] [T2Space X]
    [T2Space W] [CompactSpace S] [LocallyPathConnectedSpace W] {f g : C(S,X)}

theorem qLift_kronecker (i : C(X,W)) (hi : Function.Injective i) (A : Track f g)
    (p : C(E,W)) (v : E) (hp : IsCoveringMap (p : E → W)) (F : C(S,E))
    (hf : (p : E → W) ∘ F = i.comp f) (fi : Function.Injective f) (gi : Function.Injective g)
    (reg : Generic A) (D : Coordinate (pointedSubgroup p v)) :
    Evaluates (mapLabel p v (A.intoAmbient i).map ((A.intoAmbient i).liftFrom p hp F hf)
      ((A.intoAmbient i).liftFrom_projects p hp F hf)) D
      (qLiftInAmbient i hi A p v hp F hf fi gi reg D) := by
  let L := (A.intoAmbient i).liftFrom p hp F hf
  let hL := (A.intoAmbient i).liftFrom_projects p hp F hf
  let d := mapLabel p v (A.intoAmbient i).map L hL
  letI := covered_hausdorff hp
  letI := ambient_different_lc i hi A L fi gi reg
  letI : Finite (Crossed (A.intoAmbient i).map (pointedSubgroup p v) d) :=
    SpatialCount.finite_crossed p v (A.intoAmbient i).map L hL hp
  letI : Finite (LabelComponents d D) :=
    finite_labelComponents p v (A.intoAmbient i).map L hL hp D
  exact characteristic d D (fun q => fiberPairLabel_swap p v
    (spatialEq p (A.intoAmbient i).map L hL q)) (SpatialCount.locallyConstant p v _ L hL hp)
    (ambient_circle i hi A p v L hL hp fi gi reg D)

end SurfaceConcordance.Geometric
