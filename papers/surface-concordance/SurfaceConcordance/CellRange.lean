import SurfaceConcordance.CellMapping

/-! Evaluation of the homomorphism on all mapping-space loops, with
values computed by the original ambient obstruction. -/
noncomputable section
namespace SurfaceConcordance.Interior
open Topology Set Geometric
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {W E S : Type*} [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace S]
    {U : Set W} {f : C(S,U)} (D : Push U (range ((incl U).comp f)))
    (p : C(E,W)) (hp : IsCoveringMap (p : E → W)) (w : E) (hw : p w ∈ U)
    (F : C(S,E)) (hf : (p : E → W) ∘ F = (incl U).comp f)

def restricted : C(S,pre U p) :=
  ⟨fun s => ⟨F s,show p (F s) ∈ U by rw [show p (F s) = (f s).val from congrFun hf s]; exact (f s).property⟩,
    F.continuous.subtype_mk _⟩

theorem restricted_eq : (proj U p : pre U p → U) ∘ restricted p F hf = f :=
  funext fun s => Subtype.ext (congrFun hf s)

include hf in
theorem based_fixed (s : S) : F s ∈ pre (range ((incl U).comp f)) p :=
  ⟨s,(congrFun hf s).symm⟩

variable [PathConnectedSpace E] [T2Space W] [T2Space S] [CompactSpace S]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [ChartedSpace (Euc 4) U] [IsManifold (𝓡 4) ∞ U]
    [SecondCountableTopology S] [SecondCountableTopology U]
    (ef : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)

def ambientTheta : Additive (FundamentalGroup C(S,E) F) →+ ObstructionVector (pointedSubgroup p w) := by
  let _ := (D.lift p hp).equivalence.connected
  let u : pre U p := ⟨w,hw⟩
  let R := restricted p F hf
  exact (pushVector D p hp w u (.refl w)).comp
    ((thetaLift (proj U p) u (hp.restrictPreimage U) R (restricted_eq p F hf)
      ef.isEmbedding.injective ef.contMDiff).comp
      (loops (D.lift p hp) F R (fun _ => rfl) (based_fixed p F hf)))

variable [LocallyPathConnectedSpace W]

def pushedTrack (γ : Path F F) : Track f f :=
  loopTrack (proj U p) (restricted p F hf) (restricted_eq p F hf)
    (projected (D.lift p hp) F _ (fun _ => rfl) (based_fixed p F hf) γ)

theorem theta_track (γ : Path F F) :
    ambientTheta D p hp w hw F hf ef (mappingClass γ) =
    continuousQLiftInAmbient (incl U) IsEmbedding.subtypeVal (pushedTrack D p hp F hf γ)
      p w hp F hf ef.isEmbedding.injective ef.isEmbedding.injective ef.contMDiff ef.contMDiff := by
  let _ := (D.lift p hp).equivalence.connected
  unfold ambientTheta
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,loops_apply]
  exact continuous_compare D p hp w ⟨w,hw⟩ (.refl w) _ _ (restricted_eq p F hf)
    F hf (fun _ => rfl) _ _ _ _

theorem range_iff (a : ObstructionVector (pointedSubgroup p w)) :
    a ∈ (ambientTheta D p hp w hw F hf ef).range ↔
    ∃ A : Track f f, (A.intoAmbient (incl U)).terminalLift p hp F hf = F ∧
      continuousQLiftInAmbient (incl U) IsEmbedding.subtypeVal A p w hp F hf
        ef.isEmbedding.injective ef.isEmbedding.injective ef.contMDiff ef.contMDiff = a := by
  let _ := (D.lift p hp).equivalence.connected
  let R := restricted p F hf
  let hr := restricted_eq p F hf
  let u : pre U p := ⟨w,hw⟩
  let q := proj U p
  let hq := hp.restrictPreimage U
  let fi := ef.isEmbedding.injective
  let sf := ef.contMDiff
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨γ,e⟩ := Path.Homotopic.Quotient.mk_surjective k.toMul.toPath
    have ea : mappingClass γ = k := congrArg
      (fun c => Additive.ofMul (FundamentalGroup.fromPath c)) e
    subst k
    exact ⟨pushedTrack D p hp F hf γ,(returns p hp R F (fun _ => rfl) _ hr hf).mp
      (loopTrack_terminal q hq R hr _),(theta_track D p hp w hw F hf ef γ).symm⟩
  · rintro ⟨A,ha,rfl⟩
    have ter := (returns p hp R F (fun _ => rfl) A hr hf).mpr ha
    obtain ⟨k,hk⟩ := (mem_range_thetaLift_iff q u hq R hr fi sf _).mpr ⟨A,ter,rfl⟩
    obtain ⟨k',hk'⟩ := loops_onto (D.lift p hp) F R (fun _ => rfl) (based_fixed p F hf) k
    refine ⟨k',?_⟩
    unfold ambientTheta
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,hk',hk]
    exact continuous_compare D p hp w u (.refl w) A R hr F hf (fun _ => rfl) fi fi sf sf

end SurfaceConcordance.Interior
