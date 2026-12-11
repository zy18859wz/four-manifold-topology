import SurfaceConcordance.SevenAnnReserve

/-! Pull the actual final face of the transverse block back through the
surface embedding. Its middle curve is the original parametrized rim. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem rim_chart_of_block {S : Type} [TopologicalSpace S] [T2Space S] {f : C(S,N)}
    (ef : IsClosedEmbedding f) (c : C(Cycle,S)) (D : C(Ann × Width,Q))
    (h : IsClosedEmbedding D)
    (hc : ∀ u, includeQ (D ((1,u),zeroW)) = f (c u))
    (meet : ∀ z w, includeQ (D (z,w)) ∈ range f ↔ z.1 = 1) :
    ∃ j : C(Cycle × Width,S), IsClosedEmbedding j ∧
      (∀ u, j (u,zeroW) = c u) ∧ ∀ u w, f (j (u,w)) = includeQ (D ((1,u),w)) := by
  let e := ef.isEmbedding.toHomeomorph
  let a : C(Cycle × Width,N) :=
    ⟨fun z => includeQ (D ((1,z.1),z.2)),
      includeQ.continuous.comp (D.continuous.comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))⟩
  have mem (z : Cycle × Width) : a z ∈ range f := (meet (1,z.1) z.2).mpr rfl
  let j : C(Cycle × Width,S) :=
    ⟨fun z => e.symm ⟨a z,mem z⟩,e.symm.continuous.comp (a.continuous.subtype_mk mem)⟩
  have over (z : Cycle × Width) : f (j z) = a z :=
    congrArg Subtype.val (e.apply_symm_apply ⟨a z,mem z⟩)
  refine ⟨j,j.continuous.isClosedEmbedding ?_,fun u => ef.injective
    ((over (u,zeroW)).trans (hc u)),fun u w => over (u,w)⟩
  intro x y eq
  have hx : a x = a y := (over x).symm.trans ((congrArg f eq).trans (over y))
  have he : (((1:I),x.1),x.2) = (((1:I),y.1),y.2) :=
    h.injective (embed_Q.injective hx)
  exact Prod.ext (Prod.mk.inj (Prod.mk.inj he).1).2 (Prod.mk.inj he).2

end SurfaceConcordance.GraphBuild.Cyclic
