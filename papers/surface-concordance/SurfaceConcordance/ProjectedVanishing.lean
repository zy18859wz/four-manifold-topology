import SurfaceConcordance.EmbeddedVanishing
import SurfaceConcordance.CircleLift

/-! Circle-valued height for an embedded track. Only the bottom height must
be zero. A concordance may wind in the circle direction, so a lift need
not have height zero at the top. -/
namespace SurfaceConcordance
open Filter
open scoped Topology
variable {S E X : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [TopologicalSpace E] [PathConnectedSpace E] [TopologicalSpace X] [T2Space X]

theorem eventually_qGeneric_zero_circle (p : C(E,X)) (hc : IsCoveringMap (p : E → X))
    (b : E) (L : C(unitInterval × S,E)) (u : C(unitInterval × S,AddCircle (1:ℝ)))
    (zero_bottom : ∀ z, u (0,z) = 0)
    (hi : Function.Injective fun x => (p (L x),u x)) :
    ∀ᶠ B in 𝓝 L, ∀ _hl : LocallyConnectedSpace (LiftedCount.Different p B),
      LiftedCount.qGeneric p b B hc = 0 := by
  obtain ⟨h, hh, _, _⟩ := exists_real_height_rel u ∅ zero_bottom (by simp)
  apply eventually_qGeneric_zero p hc b L h
  intro x y he
  apply hi
  apply Prod.ext
  · exact congrArg (fun a : X × ℝ => a.1) he
  exact (hh x).symm.trans ((congrArg (fun t : ℝ => (t : AddCircle (1:ℝ))) (congrArg Prod.snd he)).trans (hh y))

end SurfaceConcordance
