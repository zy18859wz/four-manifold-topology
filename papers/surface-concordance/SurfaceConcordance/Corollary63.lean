import SurfaceConcordance.CellMarkedDifference
import SurfaceConcordance.SumPresentation

/-! Coordinate independence after arbitrary finite internal connected sums. -/
noncomputable section
namespace SurfaceConcordance
open Geometric SmoothInterior
open scoped Manifold ContDiff
universe u

/-- Hatcher, Proposition 2.45, applied to a finite-dimensional model of the
aspherical manifold. No claim about connected sums or their subgroups. -/
axiom External.aspherical_no_involution {Z : Type u} [TopologicalSpace Z]
    {HZ : Type*} [TopologicalSpace HZ] (J : ModelWithCorners ℝ (Euc 4) HZ)
    [ChartedSpace HZ Z] [IsManifold J ∞ Z] [ConnectedSpace Z]
    [T2Space Z] [SecondCountableTopology Z] (asph : HasContractibleCover Z) (z : Z)
    (a : FundamentalGroup Z z) : orderOf a ≠ 2

namespace Geometric
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z]
    {HW HZ : Type*} [TopologicalSpace HW] [TopologicalSpace HZ]
    (J : ModelWithCorners ℝ (Euc 4) HW) (JZ : ModelWithCorners ℝ (Euc 4) HZ)
    [ChartedSpace HW W] [IsManifold J ∞ W] [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
    [ChartedSpace HZ Z] [IsManifold JZ ∞ Z] [T2Space Z] [SecondCountableTopology Z] [ConnectedSpace Z]
    {w : W} {z : Z} {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    [∀ i, T2Space (P i)] {p : ∀ i, P i} {Old : Subgroup (FundamentalGroup W w)}
    (asph : HasContractibleCover Z) (M : Sum.Decomposition W w Z z P p Old)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (os : OrientedAtlas 2 S) (o : InteriorOrientation J W)
    {f : C(S,space J W)} {v : S} (hw : w ∈ J.interior W) {b : Path w (f v).val}
    (C : SubgroupCover w (surfaceImage ((inclusion J W).comp f) v b))
    (ef : InteriorEmbedding J f)

include JZ asph M in
theorem old_no_involution (a : FundamentalGroup W w) (ha : a ∈ Old) : orderOf a ≠ 2 := by
  obtain ⟨e⟩ := M.old_iso
  have h := External.aspherical_no_involution JZ asph z (e ⟨a,ha⟩)
  rwa [e.orderOf_eq,Subgroup.orderOf_mk] at h

include JZ asph M os o in
theorem corollary_6_3 {n : ℕ} (hn : 1 ≤ n) (genus : HasSurfaceGenus v n)
    (pi : Function.Injective (surfaceHom ((inclusion J W).comp f) v b))
    (inside : surfaceImage ((inclusion J W).comp f) v b ≤ Old)
    (d : Coordinate (surfaceImage ((inclusion J W).comp f) v b))
    (contained : ∀ a, label (surfaceImage ((inclusion J W).comp f) v b) a = d.val → a ∈ Old) :
    (∀ a ∈ indeterminacyInAmbient J hw C ef, a d = 0) ∧
    ∀ (g : C(S,space J W)) (eg : InteriorEmbedding J g)
      (m : EndMark ((inclusion J W).comp f) ((inclusion J W).comp g) v b C)
      (A B : Track f g), m.IsMarked (A.intoAmbient (inclusion J W)) →
      m.IsMarked (B.intoAmbient (inclusion J W)) →
      ambientMarkedValue J C ef eg A d = ambientMarkedValue J C ef eg B d := by
  have coh := Sum.connectedSum_H1 J asph M os v _ pi n hn genus inside
  have loc := (theorem_6_1 J hw C o ef hn genus pi coh).1
  have zero : ∀ a ∈ indeterminacyInAmbient J hw C ef, a d = 0 := by
    rw [loc]
    rintro _ ⟨α,rfl⟩
    exact sphereHom_zero J hw o d (fun a ha => old_no_involution JZ asph M a (contained a ha)) α
  refine ⟨zero,fun g eg m A B ha hb => ?_⟩
  have h := zero _ (ambient_difference J hw C ef eg m A B ha hb)
  rw [Finsupp.add_apply] at h
  exact add_right_cancel (h.trans (ZModModule.add_self _).symm)

end Geometric
end SurfaceConcordance
