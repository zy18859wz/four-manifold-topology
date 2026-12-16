module

public import Brunnian.CoveringLink.Main
public import Brunnian.Branched.SourceLink

/-!
# Proposition 4.1 with arbitrary total manifold

We retain the full preimage identities, in addition to identifying the
closed source with the smooth sphere. No source identification, system
of labels upstairs or peripheral basis is required as input.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits CoverGroups

theorem proposition_4_1_source {m d : ℕ} [NeZero d] {p : Fin m → ℕ}
    {i : Fin m} {M N : Four} {K : Tubed M} {U D : LinkData (Fin m)}
    (P : TheoremAInputs) (H : Branched.Inputs)
    (S : Satellite K (axisWord p) U D) (hm : 2 ≤ m) (hp : ∀ k, 0 < p k)
    (h : Nonempty (K.ext.π ≃* Zed)) {v q : V → V}
    (a : BranchedSource N (D.u i) v q d) :
    ∃ (f : V → V) (c : FreeGroup (Fin m) ≃* D.X.π) (B : BranchedLink D c i d),
      IsDiff f N.pts (sphere 4) ∧ EqOn (B.q ∘ f) q N.pts ∧ B.F.u none = f ∘ v ∧
      (∀ k : {k // k ≠ i}, f '' (N.pts ∩ q ⁻¹' D.L k.val) = ⋃ j, B.Λ.L (j,k)) ∧
      MeridianBasis D.X D.u c ∧ IncludedGenerator K.ext D.X (c (axisWord p)) ∧
      CoveringLinkConclusion K p i d B.Λ := by
  let Q := P.satellite
  obtain ⟨c,hc,ha⟩ := S.companion_group Q.axis Q.surgery Q.cut h
  have hm' : 2 ≤ Nat.card (Fin m) := by simpa using hm
  have hE := S.branch_handle P.recognition P.avoidance hm' (.axis hm hp) i
  obtain ⟨f,B,hf,hq,hv,pre⟩ := branched_of_source H c hc hE a
  exact ⟨f,c,B,hf,hq,hv,pre,hc,ha,S.covering_link P H hm hp h ha B⟩

end Brunnian
