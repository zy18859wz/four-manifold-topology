import SurfaceConcordance.CellSphere
import SurfaceConcordance.InsertTubeSum

/-! Insertion at the lower collar of an arbitrary track. The sphere,
its access, and the relative class of the tube are specified in the
interior. Both the input π₃ and the output vector use W. -/
noncomputable section
namespace SurfaceConcordance.Interior
open Topology Set Geometric Sphere
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {W E S : Type*} [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace S]
    {U : Set W} {f g : C(S,U)} (D : Push U (range ((incl U).comp f)))
    (p : C(E,W)) (hp : IsCoveringMap (p : E → W)) (w : E) (hw : p w ∈ U)
    (F : C(S,E)) (hf : (p : E → W) ∘ F = (incl U).comp f)
    [PathConnectedSpace E] [T2Space W] [LocallyPathConnectedSpace W]
    [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [ChartedSpace (Euc 4) U] [IsManifold (𝓡 4) ∞ U] [SecondCountableTopology U] [ConnectedSpace U]
    (o : OrientedAtlas 4 U) (fi : Function.Injective f) (gi : Function.Injective g)
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)
    {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T] [IsManifold (𝓡 3) ∞ T]
    [T2Space T] [CompactSpace T] [SecondCountableTopology T] [SimplyConnectedSpace T]
    {c : Sphere.Chart T} (P : Pinch S c) (sc : SmoothChart c) (A : Track f g)
    (γ : Path (⟨w,hw⟩ : pre U p) (restricted p F hf P.x.1))
    (b : C(T,U × I)) (hb : b c.pole = (f P.x.1,P.x.2))
    (hi : ∀ z, 0 < (b z).2 ∧ (b z).2 < 1)

include sc in
theorem q_insert (α : PiThree W (p w))
    (cls : atPole c (ContinuousMap.fst.comp b) (congrArg Prod.fst hb) =
      moveClass (access P f (proj U p) (restricted p F hf) (restricted_eq p F hf) ⟨w,hw⟩ γ)
        ((threeChange (incl U) D.equivalence ⟨p w,hw⟩ (.refl (p w))).symm α)) :
    let B := Concat.concat (P.inserted f b hb hi) A
    (B.intoAmbient (incl U)).terminalLift p hp F hf = (A.intoAmbient (incl U)).terminalLift p hp F hf ∧
    continuousQLiftInAmbient (incl U) IsEmbedding.subtypeVal B p w hp F hf fi gi sf sg =
      continuousQLiftInAmbient (incl U) IsEmbedding.subtypeVal A p w hp F hf fi gi sf sg +
      mH o D.equivalence hw (pointedSubgroup p w) α := by
  let _ := (D.lift p hp).equivalence.connected
  let R := restricted p F hf
  let hr := restricted_eq p F hf
  let u : pre U p := ⟨w,hw⟩
  let q := proj U p
  let hq := hp.restrictPreimage U
  let t := threeChange (incl U) D.equivalence ⟨p w,hw⟩ (.refl (p w))
  let B := Concat.concat (P.inserted f b hb hi) A
  obtain ⟨ter,h⟩ := q_sum P f b hb hi q hq R hr o u A γ sc fi gi sf sg (t.symm α) cls
  have compare (V : Track f g) := continuous_compare D p hp w u (.refl w) V R hr F hf
    (fun _ => rfl) fi gi sf sg
  have lab := transported D p hp w hw o (t.symm α)
  refine ⟨ContinuousMap.ext fun s => ?_,?_⟩
  · exact (DFunLike.congr_fun (lifted p hp B R hr F hf (fun _ => rfl)) (s,1)).symm.trans
      ((congrArg Subtype.val (DFunLike.congr_fun ter s)).trans
        (DFunLike.congr_fun (lifted p hp A R hr F hf (fun _ => rfl)) (s,1)))
  · refine (compare B).symm.trans ?_
    rw [h,map_add,compare A,lab]
    exact congrArg (fun a => _ + mH o D.equivalence hw (pointedSubgroup p w) a) (t.apply_symm_apply α)

end SurfaceConcordance.Interior
