import SurfaceConcordance.CellLocal
import SurfaceConcordance.LocalizationTrace

/-! Passing from an actual loop in a subgroup cover to a track supported
in one ball, preserving the value and terminal lift. -/
noncomputable section
namespace SurfaceConcordance.Geometric
open scoped Manifold ContDiff
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
  [ChartedSpace (Euc 2) S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [PathConnectedSpace S] [LocallyPathConnectedSpace S] {f : C(S,X)} {v : S}
  {g : ℕ} (hg : 1 ≤ g) (genus : HasSurfaceGenus v g)

include hg genus in
theorem localize_loop (p : C(E,X)) (F : C(S,E)) (hf : (p : E → X) ∘ F = f)
    (γ : Path F F) (nul : (γ.map (evaluateAt v E).continuous).Homotopic (Path.refl (F v)))
    (coh : H1Vanishing (Cell.coeff f v)) :
    ∃ B : Track f f, Sphere.Supported B ∧ RelEnds (loopTrack p F hf γ) B := by
  have e : p.comp F = f := ContinuousMap.ext (congrFun hf)
  subst f
  let δ : Path (p.comp F) (p.comp F) := γ.map (ContinuousMap.continuous_postcomp p)
  exact Cell.local_track_of_genus hg genus (γ:=δ) (nul.map p) coh

variable [IsManifold (𝓡 2) ∞ S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 4) ∞ X] [T2Space X] [SecondCountableTopology X]
  {x : X} {b : Path x (f v)} (C : SubgroupCover x (surfaceImage f v b))
  (fi : Function.Injective f) (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f)

include hg genus in
theorem indeterminacy_localized (pi : Function.Injective (FundamentalGroup.map f v))
    (coh : H1Vanishing (Cell.coeff f v)) (w : ObstructionVector (surfaceImage f v b))
    (h : w ∈ indeterminacy C fi sf) :
    ∃ B : Track f f, Sphere.Supported B ∧ (EndMark.loopMark f v b C).IsMarked B ∧
      markedValue C fi fi sf sf B = w := by
  obtain ⟨γ,nul,rfl⟩ := (mem_indeterminacy_iff_null_trace C fi sf g hg genus pi w).mp h
  let F := C.preferred f v b
  let hf := (C.preferred_spec f v b).2.1
  obtain ⟨B,supp,rel⟩ := localize_loop hg genus C.projection F hf γ nul coh
  refine ⟨B,supp,(rel.terminalLift_eq C.projection C.covering F hf).symm.trans
    (loopTrack_terminal C.projection C.covering F hf γ),?_⟩
  exact congrArg C.vectorEquiv (continuousQLift_relEnds _ C.projection C.point C.covering F hf
    fi fi sf sf _ rel.symm)

end SurfaceConcordance.Geometric
