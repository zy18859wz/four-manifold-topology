import SurfaceConcordance.MappingRecovery
import SurfaceConcordance.ContinuousLaws

/-! Section 2, equation (loop-values). The domain is mathlib's fundamental
group of the compact-open mapping space. Its multiplication convention
traverses the right-hand factor first. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open Track Concat
open scoped Manifold ContDiff
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    {f : C(S,X)} [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [PathConnectedSpace E]
    (p : C(E,X)) (v : E) (hp : IsCoveringMap (p : E → X))
    (F : C(S,E)) (hf : (p : E → X) ∘ F = f) (fi : Function.Injective f)
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)

def loopValue : Path.Homotopic.Quotient F F → ObstructionVector (pointedSubgroup p v) :=
  Quotient.lift (s := Path.Homotopic.setoid F F)
    (fun γ => continuousQLift (loopTrack p F hf γ) p v hp F hf fi fi sf sf)
    (fun _ _ h => continuousQLift_relEnds _ p v hp F hf fi fi sf sf _ (loopTrack_relEnds p F hf h))

theorem loopValue_trans (γ δ : Path.Homotopic.Quotient F F) :
    loopValue p v hp F hf fi sf (γ.trans δ) =
    loopValue p v hp F hf fi sf γ + loopValue p v hp F hf fi sf δ := by
  obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  obtain ⟨δ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ
  exact (continuousQLift_relEnds _ p v hp F hf fi fi sf sf _
    (loopTrack_trans p hp F hf γ δ).symm).trans
    (continuousQLift_concat _ _ p v hp F F hf hf fi fi fi sf sf sf (loopTrack_terminal p hp F hf γ))

def thetaLift : Additive (FundamentalGroup C(S,E) F) →+ ObstructionVector (pointedSubgroup p v) where
  toFun γ := loopValue p v hp F hf fi sf γ.toMul.toPath
  map_add' γ δ := (loopValue_trans p v hp F hf fi sf δ.toMul.toPath γ.toMul.toPath).trans (add_comm _ _)
  map_zero' := by
    let r := Path.Homotopic.Quotient.refl F
    have e : r.trans r = r := by simp [r]
    have h := loopValue_trans p v hp F hf fi sf r r
    rw [e] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem thetaLift_apply (γ : Path F F) :
    thetaLift p v hp F hf fi sf (Additive.ofMul (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk γ))) =
      continuousQLift (loopTrack p F hf γ) p v hp F hf fi fi sf sf := rfl

theorem mem_range_thetaLift_iff (q : ObstructionVector (pointedSubgroup p v)) :
    q ∈ (thetaLift p v hp F hf fi sf).range ↔
    ∃ A : Track f f, A.terminalLift p hp F hf = F ∧ continuousQLift A p v hp F hf fi fi sf sf = q := by
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toMul.toPath
    refine ⟨loopTrack p F hf γ,loopTrack_terminal p hp F hf γ,?_⟩
    exact congrArg (loopValue p v hp F hf fi sf) hγ
  · rintro ⟨A,hA,rfl⟩
    refine ⟨Additive.ofMul (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (loopOfTrack p hp F hf A hA))),?_⟩
    exact continuousQLift_relEnds _ p v hp F hf fi fi sf sf A (loopTrack_recover p hp F hf A hA).symm
end SurfaceConcordance.Geometric
