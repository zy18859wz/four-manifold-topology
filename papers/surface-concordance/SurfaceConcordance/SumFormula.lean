import SurfaceConcordance.SumVertex
import SurfaceConcordance.SumAssembly

/-! The equivariant induced-module calculation in Proposition 6.2. -/
noncomputable section
namespace SurfaceConcordance.Sum
open Geometric Representation FreeFactorAction Topology Set
open scoped MonoidAlgebra Manifold ContDiff
universe u
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z] [T2Space Z]
    {w : W} {z : Z} {k : ℕ} {P : Fin k → Type u} [∀ i, TopologicalSpace (P i)]
    [∀ i, T2Space (P i)] {p : ∀ i, P i} {Old : Subgroup (FundamentalGroup W w)}
    (asph : HasContractibleCover Z)
    (D : Decomposition W w Z z P p Old)

abbrev Decomposition.factor (i : Fin k) := (D.side i).K
def Decomposition.identification (i : Fin k) :
    D.factor i ≃* FundamentalGroup (P i) (p i) :=
  (D.fillSide i).isoGroup (D.inj_side i)
def Decomposition.coefficient (i : Fin k) : Representation ℤ (D.factor i) (PiTwo (P i) (p i)) :=
  (piTwoRep (P i) (p i)).comp (D.identification i).toMonoidHom

section
variable [PathConnectedSpace W] [LocallyPathConnectedSpace W]
    {C : SubgroupCover w ⊥} (d : Deck C)

include asph d in
theorem Decomposition.equivariant :
    ∃ η : PiTwo W w ≃ₗ[ℤ] InducedSum D.factor D.coefficient, ∀ a v i,
      η (piTwoRep W w a v) i = ind (D.factor i).subtype (D.coefficient i) a (η v i) := by
  obtain ⟨H,hH⟩ := External.universal_hurewicz d
  have zero := D.fillOld.lifted_zero d D.inj_old asph
  have iso := mv_right zero (D.mv_bijective C)
  let T := fun i => (D.side i).cover
  choose j E part bal eqv using fun i => (D.fillSide i).lifted_inclusions d (D.inj_side i) (T i)
  let Y := fun i => (T i).Total
  let q := vertexMap Y H E j
  have up : VertexSum D.factor q :=
    vertex_sum D.factor Y H E j (fun i => (D.side i).lifted C) part (D.disjoint_above C) iso
  apply module_formula D.factor D.coefficient (piTwoRep W w) q _ _ up
  · intro i g a b
    exact congrArg H.symm (bal i g a b)
  · intro i g a b
    apply H.injective
    change H (piTwoRep W w a (H.symm (hm (j i g) (E i b)))) =
      H (H.symm (hm (j i (a*g)) (E i b)))
    rw [hH,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,eqv]
end

variable {HW : Type*} [TopologicalSpace HW] [ChartedSpace HW W]
  [ConnectedSpace W] (J : ModelWithCorners ℝ (Euc 4) HW)

include asph J in
theorem Decomposition.module_iso :
    Nonempty ((piTwoRep W w).asModule ≃ₗ[ℤ[FundamentalGroup W w]]
      (action D.factor D.coefficient).asModule) := by
  letI := chart_locallyPathConnected (M:=W) J
  letI := chart_pathConnected (M:=W) J
  obtain ⟨C⟩ := chart_subgroupCover J w ⊥
  obtain ⟨d⟩ := External.universal_deck C
  obtain ⟨η,comm⟩ := D.equivariant asph d
  exact ⟨overGroupRing (piTwoRep W w) (action D.factor D.coefficient) η
    (fun a v => funext (comm a v))⟩

include asph J D in
/-- Proposition 6.2, first conclusion with the individual groups and
the coordinate action made explicit. -/
theorem connectedSum_formula :
    Nonempty (Old ≃* FundamentalGroup Z z) ∧
      ∃ (K : Fin k → Subgroup (FundamentalGroup W w))
        (e : ∀ i, K i ≃* FundamentalGroup (P i) (p i)),
        (∀ i, Separated Old (K i)) ∧
        ∃ η : PiTwo W w ≃ₗ[ℤ] InducedSum K
          (fun i => (piTwoRep (P i) (p i)).comp (e i).toMonoidHom),
          ∀ a v i, η (piTwoRep W w a v) i =
            ind (K i).subtype ((piTwoRep (P i) (p i)).comp (e i).toMonoidHom) a (η v i) := by
  letI := chart_locallyPathConnected (M:=W) J
  letI := chart_pathConnected (M:=W) J
  obtain ⟨C⟩ := chart_subgroupCover J w ⊥
  obtain ⟨d⟩ := External.universal_deck C
  exact ⟨D.old_iso,D.factor,D.identification,D.separated,D.equivariant asph d⟩

end SurfaceConcordance.Sum
