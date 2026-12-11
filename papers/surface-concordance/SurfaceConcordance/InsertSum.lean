import SurfaceConcordance.InsertRelative
import SurfaceConcordance.ContinuousLaws
/-! Connected sum as a pinch in a product collar of the original track.
The sphere may be any continuous representative of the transported class. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open Set Filter Topology Geometric SpatialCount CircleCount
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {S X E : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [TopologicalSpace X] [TopologicalSpace E]
    {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T]
    {c : Chart T} (P : Pinch S c) (f : C(S,X)) (b : C(T,X × I))
    (hb : b c.pole = (f P.x.1,P.x.2)) (int : ∀ z, 0 < (b z).2 ∧ (b z).2 < 1)
    (p : C(E,X)) (hp : IsCoveringMap (p : E → X))
    (F : C(S,E)) (hf : (p : E → X) ∘ F = f)
    (L : C(T,E)) (proj : ∀ z, p (L z) = (b z).1) (pole : L c.pole = F P.x.1)
variable [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [IsManifold (𝓡 3) ∞ T] [T2Space T] [SecondCountableTopology T]
variable [PathConnectedSpace E] [ConnectedSpace X] [CompactSpace T] [SimplyConnectedSpace T]
    (o : OrientedAtlas 4 X) (v : E) {g : C(S,X)} (A : Track f g)

theorem q_sum (γ : Path v (F P.x.1)) (sc : SmoothChart c)
    (fi : Function.Injective f) (gi : Function.Injective g)
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g) (α : PiThree X (p v))
    (cls : atPole c (ContinuousMap.fst.comp b) (congrArg Prod.fst hb) =
      moveClass (access P f p F hf v γ) α) :
    (Concat.concat (P.inserted f b hb int) A).terminalLift p hp F hf = A.terminalLift p hp F hf ∧
    continuousQLift (Concat.concat (P.inserted f b hb int) A) p v hp F hf fi gi sf sg =
      continuousQLift A p v hp F hf fi gi sf sg + mH o p v α := by
  obtain ⟨ter,q⟩ := pinch_class P f b hb int p hp F hf o v γ sc fi sf α cls
  exact ⟨Track.terminalLift_concat p hp hf hf _ A ter,
    (continuousQLift_concat _ A p v hp F F hf hf fi fi gi sf sf sg ter).trans
      (by rw [q,add_comm])⟩

end SurfaceConcordance.Sphere
