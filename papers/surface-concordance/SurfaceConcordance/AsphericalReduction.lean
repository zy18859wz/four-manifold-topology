import SurfaceConcordance.AsphericalTrace
import SurfaceConcordance.MappingRecovery

/-! An embedding loop with the same trace as a given mapping-space loop yields
a relative deformation whenever evaluation is injective on fundamental groups.
This comparison takes place in X, so no CW theorem about a chosen cover is used. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open CategoryTheory
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    [LocallyCompactSpace S] {f : C(S,X)} (p : C(E,X)) (F : C(S,E))
    (hf : (p : E → X) ∘ F = f) (v : S)

theorem relEnds_of_trace_eq
    (detect : Function.Injective (FundamentalGroup.map (evaluateAt v X) f))
    {γ δ : Path F F} (tr : traceClass v γ = traceClass v δ) :
    RelEnds (loopTrack p F hf γ) (loopTrack p F hf δ) := by
  have h : p.comp F = f := ContinuousMap.ext (congrFun hf)
  subst f
  let a := γ.map (ContinuousMap.continuous_postcomp p)
  let b := δ.map (ContinuousMap.continuous_postcomp p)
  have eq : traceClass v a = traceClass v b := by
    rw [trace_project,trace_project,tr]
  have e : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b) := detect eq
  have hom : a.Homotopic b := Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath e)
  exact loopTrack_relEnds (.id X) (p.comp F) rfl hom

theorem loopTrack_injective (δ : Path F F) (hi : ∀ t, Function.Injective (p ∘ δ t)) :
    Function.Injective (loopTrack p F hf δ).map := by
  rintro ⟨x,t⟩ ⟨y,s⟩ h
  have ht : t = s := congrArg Prod.snd h
  subst s
  exact Prod.ext (hi (Track.collarTime t) (congrArg Prod.fst h)) rfl

theorem deform_return_to_embedded (hp : IsCoveringMap (p : E → X))
    (fi : Function.Injective f) (bij : Function.Bijective (FundamentalGroup.map F v))
    (cases : Subgroup.center (FundamentalGroup S v) = ⊥ ∨ Nonempty (S ≃ₜ TwoTorus))
    (detect : Function.Injective (FundamentalGroup.map (evaluateAt v X) f))
    (A : Track f f) (ha : A.terminalLift p hp F hf = F) :
    ∃ B : Track f f, RelEnds A B ∧ Function.Injective B.map ∧ B.terminalLift p hp F hf = F := by
  let γ := loopOfTrack p hp F hf A ha
  have hi : Function.Injective (p ∘ F) := by rw [hf]; exact fi
  obtain ⟨δ,tr,inj⟩ := trace_by_embeddings p v γ hi bij cases
  exact ⟨loopTrack p F hf δ,
    (loopTrack_recover p hp F hf A ha).trans (relEnds_of_trace_eq p F hf v detect tr),
    loopTrack_injective p F hf δ inj,loopTrack_terminal p hp F hf δ⟩

end SurfaceConcordance.Geometric
