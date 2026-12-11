import SurfaceConcordance.SevenTransport
import SurfaceConcordance.SevenPatchLoops
import SurfaceConcordance.GlueSixBased
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology SmoothInterior Manifold
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open Band.Family
variable {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W] [T2Space Z]
    {k : ℕ} {P : Fin k → Type u} [∀ i,TopologicalSpace (P i)] {p : ∀ i,P i}
    {x : Z} {y : W} {L : Subgroup (FundamentalGroup W y)}

theorem carries_on (K : Set Z) (j : Z → W) (cont : ContinuousOn j K)
    (mem : x ∈ K) (base : j x = y)
    (M : Decomposition W y Z x P p L)
    (pt : M.old.v.val = y)
    (ac : M.old.access.toContinuousMap = ContinuousMap.const I y)
    (bc : M.fillOld.access.toContinuousMap = ContinuousMap.const I x)
    (recov : ∀ z ∈ K, ∃ h : j z ∈ M.old.U, M.fillOld.j ⟨j z,h⟩ = z) :
    CarriesLoops j K M.fillOld.into := by
  subst y
  let w : K := ⟨x,mem⟩
  let i : C(K,Z) := ⟨Subtype.val,continuous_subtype_val⟩
  let u : C(K,W) := ⟨fun z => j z.val,continuousOn_iff_continuous_restrict.mp cont⟩
  have h := protected_hom i u w M pt ac bc (fun z => recov z z.property)
  rw [map_at_refl,map_at_refl] at h
  intro g b inside eq
  let a : Path w w :=
    ⟨⟨fun t => ⟨g t,inside t⟩,g.continuous.subtype_mk _⟩,Subtype.ext g.source,Subtype.ext g.target⟩
  have aa : a.map i.continuous = g := Path.ext rfl
  have ab : a.map u.continuous = b := Path.ext (funext eq)
  have t := DFunLike.congr_fun h (FundamentalGroup.fromPath ⟦a⟧)
  change FundamentalGroup.fromPath ⟦a.map u.continuous⟧ =
    M.fillOld.into (FundamentalGroup.fromPath ⟦a.map i.continuous⟧) at t
  rw [aa,ab] at t
  exact t.symm

end SurfaceConcordance.Sum.Glue.Six
