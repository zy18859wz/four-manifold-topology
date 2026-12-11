import SurfaceConcordance.ImageProducts
import SurfaceConcordance.SumNormalizer

/-! Comparison at the terminal basepoint avoids assuming equality of the
two basepoint images or assuming that the preferred access path is constant.
Lean's fundamental-group product traverses the right factor first. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology CircleCount Geometric SmoothInterior
open scoped Manifold ContDiff
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Geometric
open CategoryTheory
variable {X E S : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace S]
    {f g : C(S,X)} (v : S) (T A : Track f g)

def traceDifference : FundamentalGroup X (g v) :=
  .of (inv (FundamentalGroupoid.fromPath ⟦T.spaceHomotopy.evalAt v⟧) ≫
    FundamentalGroupoid.fromPath ⟦A.spaceHomotopy.evalAt v⟧)

def endTrace (B : Track g g) : FundamentalGroup X (g v) :=
  FundamentalGroup.fromPath ⟦B.spaceHomotopy.evalAt v⟧

theorem traceDifference_central :
    traceDifference v T A ∈ Subgroup.centralizer ((FundamentalGroup.map g v).range : Set _) := by
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨a,rfl⟩
  let t := FundamentalGroupoid.fromPath ⟦T.spaceHomotopy.evalAt v⟧
  let b := FundamentalGroupoid.fromPath ⟦A.spaceHomotopy.evalAt v⟧
  have ht : (FundamentalGroup.map f v a).asHom ≫ t = t ≫ (FundamentalGroup.map g v a).asHom :=
    conjugate_eval v T.spaceHomotopy a
  have ha : (FundamentalGroup.map f v a).asHom ≫ b = b ≫ (FundamentalGroup.map g v a).asHom :=
    conjugate_eval v A.spaceHomotopy a
  apply End.ext
  change (inv t ≫ b) ≫ (FundamentalGroup.map g v a).asHom =
    (FundamentalGroup.map g v a).asHom ≫ inv t ≫ b
  apply (cancel_epi t).mp
  simp only [Category.assoc,IsIso.hom_inv_id_assoc,← Category.assoc t
    (FundamentalGroup.map g v a).asHom,← ht,ha]

variable (p : C(E,X)) (hp : IsCoveringMap (p : E → X)) (F : C(S,E)) (hf : (p : E → X) ∘ F = f)
theorem eval_terminal :
    hp.monodromy (Path.Homotopic.Quotient.mk (A.spaceHomotopy.evalAt v)) ⟨F v,congrFun hf v⟩ =
      ⟨A.terminalLift p hp F hf v,congrFun (A.terminalLift_projects p hp F hf) v⟩ := by
  apply Subtype.ext
  exact hp.monodromy_eq_apply_one
    (Γ := (A.liftFrom p hp F hf).comp ((ContinuousMap.const I v).prodMk (.id _)))
    (funext (fun t => A.liftFrom_projects p hp F hf (v,t))) (A.liftFrom_start p hp F hf v)

theorem eval_surface (G : C(S,E)) (hg : (p : E → X) ∘ G = g) (a : FundamentalGroup S v) :
    hp.monodromy (FundamentalGroup.map g v a).asHom ⟨G v,congrFun hg v⟩ =
      ⟨G v,congrFun hg v⟩ := by
  obtain ⟨l,hl⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change hp.monodromy (a.toPath.map g) _ = _
  rw [← hl,← Path.Homotopic.Quotient.mk_map]
  apply Subtype.ext
  exact (hp.monodromy_eq_apply_one (γ := l.map g.continuous) (e := ⟨G v,congrFun hg v⟩) (Γ:=G.comp l.toContinuousMap)
    (funext fun t => congrFun hg (l t)) (congrArg G l.source)).trans (congrArg G l.target)

theorem terminal_after_loop [ConnectedSpace S] (B : Track g g)
    (member : endTrace v B * traceDifference v T A ∈ (FundamentalGroup.map g v).range) :
    (Concat.concat A B).terminalLift p hp F hf = T.terminalLift p hp F hf := by
  obtain ⟨a,ha⟩ := member
  let U := A.terminalLift p hp F hf
  let hu := A.terminalLift_projects p hp F hf
  let G := T.terminalLift p hp F hf
  let hg := T.terminalLift_projects p hp F hf
  have paths : (Path.Homotopic.Quotient.mk (A.spaceHomotopy.evalAt v)).trans
      (Path.Homotopic.Quotient.mk (B.spaceHomotopy.evalAt v)) =
      (Path.Homotopic.Quotient.mk (T.spaceHomotopy.evalAt v)).trans
      (FundamentalGroup.map g v a).asHom := by
    let t := FundamentalGroupoid.fromPath ⟦T.spaceHomotopy.evalAt v⟧
    let r := FundamentalGroupoid.fromPath ⟦A.spaceHomotopy.evalAt v⟧
    let c := FundamentalGroupoid.fromPath ⟦B.spaceHomotopy.evalAt v⟧
    have eq : (FundamentalGroup.map g v a).asHom = (inv t ≫ r) ≫ c := congrArg End.asHom ha
    change r ≫ c = t ≫ (FundamentalGroup.map g v a).asHom
    rw [eq,Category.assoc,IsIso.hom_inv_id_assoc]
  have ev := congrArg (fun q => hp.monodromy q ⟨F v,congrFun hf v⟩) paths
  dsimp only at ev
  rw [hp.monodromy_trans_apply,hp.monodromy_trans_apply,eval_terminal v A p hp F hf,
      eval_terminal v T p hp F hf,eval_terminal v B p hp U hu,eval_surface v p hp G hg a] at ev
  rw [Track.terminalLift_concat p hp hf hu A B rfl]
  apply ContinuousMap.ext
  exact fun x => congrFun (hp.eq_of_comp_eq (B.terminalLift p hp U hu).continuous G.continuous
    ((B.terminalLift_projects p hp U hu).trans hg.symm) v (congrArg Subtype.val ev)) x

end Geometric
end SurfaceConcordance
