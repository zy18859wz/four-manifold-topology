module

public import Brunnian.Partner.BoundaryMatch

/-!
# A single relative collar theorem

Only a germ of a boundary-fixing diffeomorphism on a compact union of
boundary components is prescribed. Relative collar uniqueness followed
by isotopy extension realizes it with support in any given neighborhood.
See Hirsch, *Differential Topology*, chapters 4 and 8.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function Filter Topology Branched

/-- The local, compactly supported form of uniqueness of smooth collars.
The ambient manifold can be noncompact. The condition on U makes C a
relatively open and closed subset of its boundary. -/
def SupportedBoundaryGerm : Prop :=
  ∀ {H C U : Region}, ManifoldDim 4 H → IsCompact C → C ⊆ bd4 H →
    IsOpen U → C ⊆ U → bd4 H ∩ U ⊆ C →
    ∀ {r : V → V}, EqOn r id C → (∀ x ∈ C, NearDiff r H H x) →
    ∃ (e : V → V) (K : Region), IsDiff e H H ∧ IsCompact K ∧ K ⊆ H ∩ U ∧
      EqOn e id (H \ K) ∧ ∀ x ∈ C, e =ᶠ[𝓝[H] x] r

theorem standard_boundary_germ (b : SupportedBoundaryGerm) : BoundaryGerm := by
  intro H m c r hr near
  obtain ⟨e,_,d,_,_,_,g⟩ := b m (closed_face m c) Subset.rfl isOpen_univ
    (subset_univ _) inter_subset_left hr near
  exact ⟨e,d,g⟩

end Brunnian
