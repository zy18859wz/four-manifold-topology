import IXPageReader
import Batteries.Tactic.OpenPrivate

/-! A degree-one circle map acts trivially on degrees after any continuous
precomposition. This statement allows an arbitrary image of the basepoint. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.SurfaceBanks
open Rim RimIncidence Rim.RoofStep Rim.DisjointMeridian
open private reader read_turn from VIIIBoundaryClassification

theorem degree_one_comp (f v : C(Circle,Circle)) (one : signedDegree f=.ofAdd 1) :
    signedDegree (f.comp v)=signedDegree v := by
  let t:=toLoop (.mk Cutoff.turn)
  let idc:=ContinuousMap.id Circle
  have reflVal : rebase (Path.refl (1:Circle)) t=t := by
    apply toPathClass_injective; simp [rebase,atStart]
  have h := read_turn f idc Cutoff.turn (Path.refl 1) (fun _=>rfl)
  have act : reader f 1 t=.ofAdd 1 := by
    rw [show f.comp idc=f from rfl] at h
    change reader f 1 (rebase (Path.refl 1) t)=_ at h
    rw [reflVal] at h; exact h.trans one
  have law (x:Loops Circle 1) : reader f 1 x=winding 1 x := by
    let n:=(winding 1 x).toAdd
    have eqn : t ^ n=x := by
      apply (winding 1).injective
      rw [map_zpow,Cutoff.winding_turn]
      change Multiplicative.ofAdd ((winding 1 x).toAdd*1)=_
      rw [mul_one]; rfl
    rw [←eqn,map_zpow,map_zpow,act,Cutoff.winding_turn]
  let a:=PathConnectedSpace.somePath 1 (v 1)
  let b:=Cutoff.turn.map v.continuous
  have read:=read_turn f v b a (fun _=>rfl)
  rw [←read,law]
  change winding 1 (rebase a (toLoop (.mk b)))=winding 1 (rebase a (meridian v 1))
  unfold meridian; rw [←Cutoff.winding_turn,MulEquiv.symm_apply_apply]; rfl

theorem pageReader_comp (r : ℕ) (b : Bool) (v : C(Circle,Circle)) :
    signedDegree (((pageReader r).comp (model r b)).comp v)=signedDegree v :=
  degree_one_comp _ v (pageReader_degree r b)
end EmbeddedSurfaces.Geometry.SurfaceBanks
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.degree_one_comp
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.pageReader_comp
