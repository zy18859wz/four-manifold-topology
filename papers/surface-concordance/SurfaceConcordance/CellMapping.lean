import SurfaceConcordance.CellCount

/-! Mapping-space loops in the whole cover. A collar push fixes the
preferred lift. On the restricted cover it induces the identity on
mapping-space π₁, so every interior class still occurs. -/
noncomputable section
namespace SurfaceConcordance.Interior
open Topology Set Geometric
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {W E S : Type*} [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace S]
    {U K : Set W} (D : Push U K) [LocallyCompactSpace S]
    (F : C(S,W)) (R : C(S,U)) (same : ∀ s, (R s).val = F s) (fix : ∀ s, F s ∈ K)

def composeMap {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (j : C(Y,Z)) :
    C(C(S,Y),C(S,Z)) := ⟨fun a => j.comp a,ContinuousMap.continuous_postcomp j⟩

include same fix in
theorem post_eq : composeMap D.retract F = R :=
  ContinuousMap.ext fun s => Subtype.ext ((D.fix 1 _ (fix s)).trans (same s).symm)

def loops : Additive (FundamentalGroup C(S,W) F) →+ Additive (FundamentalGroup C(S,U) R) :=
  (FundamentalGroup.mapOfEq (composeMap D.retract) (post_eq D F R same fix)).toAdditive

def projected (γ : Path F F) : Path R R :=
  (γ.map (composeMap D.retract).continuous).cast (post_eq D F R same fix).symm
    (post_eq D F R same fix).symm

theorem loops_apply (γ : Path F F) :
    loops D F R same fix (mappingClass γ) = mappingClass (projected D F R same fix γ) := by
  apply Additive.toMul.injective
  change FundamentalGroup.mapOfEq _ _ _ = _
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

theorem loops_onto : Function.Surjective (loops D F R same fix) := by
  intro a
  obtain ⟨γ,e⟩ := Path.Homotopic.Quotient.mk_surjective a.toMul.toPath
  have ea : mappingClass γ = a := congrArg
    (fun k => Additive.ofMul (FundamentalGroup.fromPath k)) e
  have start : F = composeMap (incl U) R := ContinuousMap.ext (fun s => (same s).symm)
  let δ : Path F F := (γ.map (composeMap (incl U)).continuous).cast start start
  let L (z : I × I) : C(S,U) :=
    ⟨fun s => ⟨D.h (z.1,(γ z.2 s).val),D.stay _ _ (γ z.2 s).property⟩,
      (D.h.continuous.comp (continuous_const.prodMk (γ z.2).continuous.subtype_val)).subtype_mk _⟩
  have ct : Continuous L := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply Continuous.subtype_mk
    exact D.h.continuous.comp (continuous_fst.fst.prodMk
      (continuous_eval.comp ((γ.continuous.comp continuous_fst.snd).prodMk continuous_snd)).subtype_val)
  have rel : γ.Homotopic (projected D F R same fix δ) := by
    refine ⟨⟨⟨⟨L,ct⟩,fun t => ContinuousMap.ext fun s => Subtype.ext (D.start _),
      fun _ => rfl⟩,?_⟩⟩
    intro t r hr
    have er : γ r = R := by
      rcases hr with h|h
      · exact h.symm ▸ γ.source
      · exact (show r = 1 from h).symm ▸ γ.target
    exact ContinuousMap.ext fun s => Subtype.ext
      (D.fix t _ (by rw [er,same]; exact fix s))
  refine ⟨mappingClass δ,?_⟩
  rw [loops_apply,← ea]
  exact congrArg (fun k => Additive.ofMul (FundamentalGroup.fromPath k))
    (Path.Homotopic.Quotient.eq.mpr rel.symm)

end SurfaceConcordance.Interior
