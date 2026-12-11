import SurfaceConcordance.ProductCorrection

/-! Every embedding loop gives an embedded collared track with the original
trace class. The circle motion is made on the actual spatial product and
works for every based loop, so no choice of winding sign is needed. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology CircleCount Geometric SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Geometric
open Track
variable {S X W : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace W]
  (i : C(X,W)) (g : C(S,X)) (v : S)

theorem realize_loop_trace (F : g.Homotopy g)
    (emb : ∀ t, Function.Injective (fun x => F (t,x))) :
    ∃ B : Track g g, Function.Injective B.map ∧
      endTrace v (B.intoAmbient i) =
        FundamentalGroup.map i (g v) (FundamentalGroup.fromPath ⟦F.evalAt v⟧) := by
  let B : Track g g := ofLiftedHomotopy (ContinuousMap.id X) rfl rfl F
  refine ⟨B,?_,?_⟩
  · rintro ⟨x,t⟩ ⟨y,r⟩ e
    have eq : t = r := congrArg Prod.snd e
    subst r
    exact Prod.ext (emb (collarTime t) (congrArg Prod.fst e)) rfl
  · let a := (F.evalAt v).map i.continuous
    have e : (B.intoAmbient i).spaceHomotopy.evalAt v = a.reparam collarTime
        collarTime_continuous collarTime_zero.self_of_nhds collarTime_one.self_of_nhds := by
      apply Path.ext
      rfl
    unfold endTrace
    rw [e]
    apply congrArg FundamentalGroup.fromPath
    exact Path.Homotopic.Quotient.eq.mpr ⟨(Path.Homotopy.reparam a collarTime
      collarTime_continuous collarTime_zero.self_of_nhds collarTime_one.self_of_nhds).symm⟩

variable {N Q : Type*} [TopologicalSpace N] [TopologicalSpace Q]
  [AddCommGroup Q] [IsTopologicalAddGroup Q]

def orbitInProduct (x : N × Q) : C(Q,N × Q) := (ContinuousMap.const _ x.1).prodMk (.id _)

theorem product_rotations (i : C(N × Q,W)) (g : C(S,N × Q)) (gi : Function.Injective g)
    (v : S) (a : FundamentalGroup Q (g v).2) :
    ∃ B : Track g g, Function.Injective B.map ∧
      endTrace v (B.intoAmbient i) =
        FundamentalGroup.map i (g v) (FundamentalGroup.map (orbitInProduct (g v)) (g v).2 a) := by
  obtain ⟨l,hl⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  let F : g.Homotopy g :=
    { toFun := fun z => ((g z.2).1,(g z.2).2 - (g v).2 + l z.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun s => by simp
      map_one_left := fun s => by simp }
  have emb (t : I) : Function.Injective (fun s => F (t,s)) := by
    intro s r e
    have q : (g s).2 - (g v).2 + l t = (g r).2 - (g v).2 + l t := congrArg Prod.snd e
    have ep := congrArg Prod.fst e
    exact gi (Prod.ext ep (sub_left_inj.mp (add_right_cancel q)))
  have e : F.evalAt v = l.map (orbitInProduct (g v)).continuous := by
    apply Path.ext
    funext t
    exact Prod.ext rfl (by change (g v).2 - (g v).2 + l t = l t; simp)
  obtain ⟨B,hB,h⟩ := realize_loop_trace i g v F emb
  refine ⟨B,hB,h.trans (congrArg (FundamentalGroup.map i (g v)) ?_)⟩
  rw [e]
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk (l.map (orbitInProduct (g v)).continuous) = a.toPath.map (orbitInProduct (g v))
  rw [← hl,Path.Homotopic.Quotient.mk_map]
end Geometric
end SurfaceConcordance
