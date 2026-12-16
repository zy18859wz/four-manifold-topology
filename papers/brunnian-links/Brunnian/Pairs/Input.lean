module

public import Brunnian.Partner.Supported

/-!
# Supported uniqueness of collars with a marked submanifold

At points where the marked subset meets the specified boundary components
it has simultaneous half-space charts. No condition on its shape elsewhere
is needed since the support can be shrunk around those components.

This is the relative form of smooth collar uniqueness and isotopy extension
(Hirsch, *Differential Topology*, Chapters 4 and 8). In adapted charts one
takes the inward vector fields tangent to the marked half-plane. These two
conditions are preserved by partitions of unity and convex interpolation.
The isotopy of collars preserves the marked part and its velocity field
therefore extends with this same tangency condition. A cutoff near the
compact boundary part gives the specified support.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Filter Topology Branched

/-- A chart identifying a neighborhood in the pair with an open part
of the coordinate half-space and its coordinate half-plane. -/
def NeatSurfaceAt (H T : Region) (x : V) : Prop :=
  ∃ f, NearDiff f H (half 4) x ∧ NearDiff f T (half 2) x ∧ f x 0 = 0

/-- Relative boundary-germ uniqueness, with support in an arbitrary
neighborhood of a compact union C of boundary components of H. -/
def SupportedPairGerm : Prop :=
  ∀ {H C U T : Region}, ManifoldDim 4 H → IsCompact C → C ⊆ bd4 H →
    IsOpen U → C ⊆ U → bd4 H ∩ U ⊆ C →
    IsClosed T → T ⊆ H → (∀ x ∈ C ∩ T, NeatSurfaceAt H T x) →
    ∀ {r : V → V}, EqOn r id C → (∀ x ∈ C, NearDiff r H H x) →
      (∀ x ∈ C ∩ T, NearDiff r T T x) →
    ∃ (e : V → V) (K : Region), IsDiff e H H ∧ IsCompact K ∧ K ⊆ H ∩ U ∧
      EqOn e id (H \ K) ∧ (∀ x ∈ C, e =ᶠ[𝓝[H] x] r) ∧ e '' T = T

/-- The empty marked subset recovers the ordinary collar input. -/
theorem SupportedPairGerm.plain (h : SupportedPairGerm) : SupportedBoundaryGerm := by
  intro H C U hm cc cb ho cu hb r eq near
  obtain ⟨e,K,d,ck,ku,fix,eg,_⟩ := h hm cc cb ho cu hb isClosed_empty
    (empty_subset H) (by simp) eq near (by simp)
  exact ⟨e,K,d,ck,ku,fix,eg⟩

end Brunnian
