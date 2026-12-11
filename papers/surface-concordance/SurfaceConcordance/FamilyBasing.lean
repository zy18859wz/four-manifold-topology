import SurfaceConcordance.CoherentFamily
import SurfaceConcordance.TraceCorrection

/-! The initial sheet for an arbitrary member comes from an actual
base path and has the same whiskered group homomorphism. No normality. -/
noncomputable section
namespace SurfaceConcordance.Band.Family
open Set Filter Topology Geometric Manifold CircleCount
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}
    (B : ℕ+ → Patch f)
    (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (L R : Finset ℕ+)

open CategoryTheory
section
variable {W E : Type*} [TopologicalSpace W] [TopologicalSpace E]
    {u g : C(S,W)} (A : Track u g) (p : C(E,W)) (hp : IsCoveringMap (p : E → W))
    (v : E) (s : S) (a : Path (p v) (u s)) (F : C(S,E)) (hf : (p : E → W) ∘ F = u)
    (start : F s = (preferredPoint p hp v u s a).val)
include start in
theorem transport_access :
    ∃ b : Path (p v) (g s), surfaceHom g s b = surfaceHom u s a ∧
      A.terminalLift p hp F hf s = (preferredPoint p hp v g s b).val := by
  let c := A.spaceHomotopy.evalAt s
  refine ⟨a.trans c,?_,?_⟩
  · apply MonoidHom.ext
    intro x
    apply End.ext
    let d := FundamentalGroupoid.fromPath ⟦a⟧
    let r := FundamentalGroupoid.fromPath ⟦c⟧
    have h : (FundamentalGroup.map u s x).asHom ≫ r = r ≫ (FundamentalGroup.map g s x).asHom :=
      conjugate_eval s A.spaceHomotopy x
    have e : FundamentalGroupoid.fromPath ⟦a.trans c⟧ = d ≫ r := by
      exact Path.Homotopic.Quotient.mk_trans _ _
    change FundamentalGroupoid.fromPath ⟦a.trans c⟧ ≫ (FundamentalGroup.map g s x).asHom ≫
      inv (FundamentalGroupoid.fromPath ⟦a.trans c⟧) =
      d ≫ (FundamentalGroup.map u s x).asHom ≫ inv d
    rw [e,Category.assoc,← Category.assoc r,← h,IsIso.inv_comp]
    simp only [Category.assoc,IsIso.hom_inv_id_assoc]
  · have e : hp.monodromy (Path.Homotopic.Quotient.mk a) ⟨v,rfl⟩ = ⟨F s,congrFun hf s⟩ :=
      Subtype.ext start.symm
    change _ = (hp.monodromy (Path.Homotopic.Quotient.mk (a.trans c)) ⟨v,rfl⟩).val
    rw [Path.Homotopic.Quotient.mk_trans,hp.monodromy_trans_apply,e]
    exact congrArg Subtype.val (eval_terminal s A p hp F hf).symm

end
variable [T2Space S] [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    (sm : ∀ i, (B i).Smooth) (ef : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)

variable {W : Type*} [TopologicalSpace W] (i : C(X,W)) [PathConnectedSpace S]
    [LocallyPathConnectedSpace S] (s : S) {w : W} (a : Path w (i (f s)))
    (C : SubgroupCover w (surfaceImage (i.comp f) s a))

theorem based_member :
    ∃ b : Path (C.projection C.point) (i (member B L disj sm ef s)),
      surfaceHom (i.comp (member B L disj sm ef)) s b =
        surfaceHom (i.comp f) s (C.access (i.comp f) s a) ∧
      preferred B disj sm ef i s a C L s =
        (preferredPoint C.projection C.covering C.point (i.comp (member B L disj sm ef)) s b).val := by
  let U := i.comp (member B L disj sm ef)
  let T := (track B ∅ L disj sm ef).intoAmbient i
  let p := C.projection
  let hp := C.covering
  let F := C.preferred (i.comp f) s a
  let hf := (C.preferred_spec (i.comp f) s a).2.1
  have start := (C.preferred_spec (i.comp f) s a).1
  have eq : i.comp (member B ∅ disj sm ef) = i.comp f := by rw [member_empty]
  have aux (u : C(S,W)) (A : Track u U) (e : u = i.comp f) :
      ∃ b : Path (p C.point) (U s), surfaceHom U s b =
        surfaceHom (i.comp f) s (C.access (i.comp f) s a) ∧
        A.terminalLift p hp F (hf.trans (congrArg DFunLike.coe e.symm)) s =
          (preferredPoint p hp C.point U s b).val := by
    subst u
    exact transport_access A p hp C.point s (C.access (i.comp f) s a) F hf start
  exact aux _ T eq

end SurfaceConcordance.Band.Family
