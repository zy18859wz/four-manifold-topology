import SurfaceConcordance.GraphSixWindow
import SurfaceConcordance.SubgroupCover

/-! The detector on loops through the folded thickening, and actual
based subgroup membership for an annulus ending on the given surface. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set CategoryTheory
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem window_loop (γ : Path baseN baseN) (w : ∀ t, γ t ∈ window) :
    detector (FundamentalGroup.fromPath ⟦γ⟧) = 1 := by
  let a : C(I,Q) := project.comp ⟨fun t => ⟨γ t,w t⟩,γ.continuous.subtype_mk _⟩
  have e (t : I) : attach.L (a t) = fold (γ t) := project_eq _
  have ep (t : I) (h : γ t = baseN) : a t = baseQ :=
    attach.inj_left ((e t).trans (congrArg fold (h.trans basepoint.symm)))
  let β : Path baseQ baseQ := ⟨a,ep 0 γ.source,ep 1 γ.target⟩
  have h : detector (FundamentalGroup.mapOfEq includeQ basepoint
      (FundamentalGroup.fromPath ⟦β⟧)) = 1 :=
    thick_kernel (show _ ∈ thickGroup from ⟨_,rfl⟩)
  rw [← h,FundamentalGroup.mapOfEq_apply]
  apply congrArg Klein.detect
  apply End.ext
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  exact congrArg toV (e t).symm

variable {S : Type} [TopologicalSpace S] {f : C(S,N)} {v : S}

theorem window_subgroup (a : Path baseN (f v)) (aw : ∀ t, a t ∈ window)
    (fw : ∀ z, f z ∈ window) : surfaceImage f v a ≤ detector.ker := by
  rintro _ ⟨g,rfl⟩
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  have eq : g = FundamentalGroup.fromPath ⟦p⟧ := End.ext hp.symm
  rw [eq]
  let b := a.trans ((p.map f.continuous).trans a.symm)
  have e : surfaceHom f v a (FundamentalGroup.fromPath ⟦p⟧) =
      FundamentalGroup.fromPath ⟦b⟧ := by
    apply End.ext
    change FundamentalGroupoid.fromPath ⟦a⟧ ≫
        (FundamentalGroup.map f v (FundamentalGroup.fromPath ⟦p⟧)).asHom ≫
        inv (FundamentalGroupoid.fromPath ⟦a⟧) = FundamentalGroupoid.fromPath ⟦b⟧
    rw [← Groupoid.inv_eq_inv]
    rfl
  rw [e]
  apply window_loop
  intro t
  dsimp only [b]
  rw [Path.trans_apply]
  split
  · exact aw _
  rw [Path.trans_apply]
  split
  · exact fw _
  · exact aw _

def oldCircle : C(Cycle,N) :=
  ⟨fun u => includeQ (topAnn (Concat.mid,u)),
    includeQ.continuous.comp (topAnn.continuous.comp (continuous_const.prodMk continuous_id))⟩

def loopOnce : Path (0:Cycle) 0 where
  toFun t := ang t
  continuous_toFun := ang.continuous.comp continuous_subtype_val
  source' := AddCircle.coe_zero (1:ℝ)
  target' := by change ((1:ℝ):Cycle) = 0; simp

theorem old_boundary :
    FundamentalGroup.mapOfEq oldCircle (show oldCircle 0 = baseN from basepoint)
      (FundamentalGroup.fromPath ⟦loopOnce⟧) = boundaryN := by
  rw [FundamentalGroup.mapOfEq_apply]
  apply End.ext
  let b := (Klein.projected (g:=Klein.boundaryMotion) Klein.rimLift).map includeV.continuous
  have h : (loopOnce.map oldCircle.continuous).cast basepoint.symm basepoint.symm = b := by
    ext t
    change includeQ (topAnn (Concat.mid,ang t)) = includeV (Klein.piV (Klein.rimLift t))
    rw [Klein.rimLift_band 0]
    exact (identified_rim 0 (ang t)).symm
  exact congrArg Path.Homotopic.Quotient.mk h

theorem cylinder_relation {F : C(Cycle,N)} {c : C(Cycle,S)} {x : N}
    (e : F 0 = x) (H : F.Homotopy (f.comp c)) :
    surfaceHom f (c 0) ((H.evalAt 0).cast e.symm rfl)
      (FundamentalGroup.map c 0 (FundamentalGroup.fromPath ⟦loopOnce⟧)) =
    FundamentalGroup.mapOfEq F e (FundamentalGroup.fromPath ⟦loopOnce⟧) := by
  subst x
  rw [FundamentalGroup.mapOfEq_apply]
  have he := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H loopOnce)
  rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_map,Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.map_comp] at he
  let β := FundamentalGroupoid.fromPath ⟦H.evalAt 0⟧
  let m := FundamentalGroup.fromPath ⟦loopOnce⟧
  have q : (FundamentalGroup.map F 0 m).asHom ≫ β =
      β ≫ (FundamentalGroup.map f (c 0) (FundamentalGroup.map c 0 m)).asHom := he
  apply End.ext
  change β ≫ (FundamentalGroup.map f (c 0) (FundamentalGroup.map c 0 m)).asHom ≫ inv β =
    (FundamentalGroup.map F 0 m).asHom
  rw [← Category.assoc,← q,Category.assoc,IsIso.hom_inv_id,Category.comp_id]

def accessPath {c : C(Cycle,S)} (H : oldCircle.Homotopy (f.comp c)) :
    Path baseN (f (c 0)) := (H.evalAt 0).cast basepoint.symm rfl

theorem old_mem {c : C(Cycle,S)} (H : oldCircle.Homotopy (f.comp c)) :
    boundaryN ∈ surfaceImage f (c 0) (accessPath H) :=
  ⟨_,(cylinder_relation (f:=f) (c:=c) (F:=oldCircle) basepoint H).trans old_boundary⟩
end SurfaceConcordance.GraphBuild.Cyclic


