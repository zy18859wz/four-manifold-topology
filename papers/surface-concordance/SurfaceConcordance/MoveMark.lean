import SurfaceConcordance.MoveCore

/-! Compare the specified physical loop to the two points of the
preferred lifted chart. The radial lift uses the inverse rescaling. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}


variable {M W E : Type*} [TopologicalSpace M] [TopologicalSpace W] [TopologicalSpace E]
    {e : C(M × ℝ,X)} {b : Cylinder → M} {O : Set X}
    [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] {B : Patch f}
    (i : C(X,W)) (hi : Function.Injective i)
    (p : C(E,W)) (hp : IsCoveringMap (p : E → W))
    (v : E) (s : S) (a : Path (p v) (i (f s)))
    (F : C(S,E)) (hf : (p : E → W) ∘ F = i.comp f)
    (start : F s = (preferredPoint p hp v (i.comp f) s a).val)
    [PathConnectedSpace E] [PathConnectedSpace S] [LocallyPathConnectedSpace S]

include hi start in
theorem Adapted.core_label (h : Adapted B e b O) (fi : Function.Injective f)
    (t : FundamentalGroup W (p v)) (core : IsCore e b i f s a t) :
    fiberPairLabel p v (B.tubeLift i p hp F hf (center half))
      (B.tubeLift i p hp F hf (center 0)) (B.close i p hp F hf) =
    label (pointedSubgroup p v) t := by
  obtain ⟨u,one,rad⟩ := h.radial
  obtain ⟨z,η,r,c,hr,hc,rfl⟩ := core
  have ez : z = B.site 0 := by
    apply fi
    apply hi
    have w := hr 0
    rw [r.source] at w
    rw [Patch.site,B.initial,rad _ _ (by norm_num),one]
    simpa using w
  subst z
  let l := hp.liftPath a v a.source
  have pl : (p : E → W) ∘ l = a := hp.liftPath_lifts _ _ _
  have init : l 0 = v := hp.liftPath_zero _ _ _
  have last : l 1 = F s := (hp.monodromy_eq_apply_one (γ:=a) (e:=⟨v,rfl⟩)
    (Γ:=l) pl init).symm.trans start.symm
  let α : Path v (F s) := ⟨l,init,last⟩
  let β := α.trans (η.map F.continuous)
  have pb : ∀ z, p (β z) = (a.trans (η.map (i.comp f).continuous)) z :=
    trans_proj p (k:=α) (l:=η.map F.continuous) (fun z => congrFun pl z)
      (fun z => congrFun hf (η z))
  let Q := B.tubeLift i p hp F hf
  let R : Path (F (B.site 0)) (Q (center 0)) :=
    ((inward u one).map Q.continuous).cast (B.at_edge i p hp F hf (0,0)).symm rfl
  have pr (z : I) : p (R z) = r z := by
    change p (B.tubeLift i p hp F hf (0,0,u.back (1-z.val),0)) = _
    rw [B.tube_proj,hr]
    have hz : 1-z.val ∈ Icc (0:ℝ) 1 := ⟨by linarith [z.property.2],by linarith [z.property.1]⟩
    obtain ⟨y,hy,ey⟩ := intermediate_value_Icc zero_le_one u.smooth.continuous.continuousOn
      (show 1-z.val ∈ Icc (u 0) (u 1) by rwa [u.zero,one])
    rw [← ey,u.inv,rad _ _ hy]
  have pc (z : I) : p (B.halfArc i p hp F hf z) = c z := by
    change p (B.tubeLift i p hp F hf (((z.val/2:ℝ):UnitAddCircle),0,0,0)) = _
    rw [B.tube_proj,hc,rad _ _ (by norm_num),u.zero]
  have pk := trans_proj p pb pr
  exact project_label p (B.close i p hp F hf) ((β.trans R).trans (B.halfArc i p hp F hf))
    (β.trans R) _ _ (trans_proj p pk pc) pk

theorem single_transport {x : W} {H : Subgroup (FundamentalGroup W x)} (C : SubgroupCover x H)
    (t : FundamentalGroup W x)
    (q : ObstructionVector (pointedSubgroup C.projection C.point))
    (h : ∃ D : Coordinate (pointedSubgroup C.projection C.point),
      D.val = label _ (C.over.symm ▸ t : FundamentalGroup W (C.projection C.point)) ∧
        q = Finsupp.single D 1) :
    ∃ D : Coordinate H, D.val = label _ t ∧ C.vectorEquiv q = Finsupp.single D 1 := by
  rcases C with @⟨E,top,pc,p,hp,w,hw,im⟩
  subst x
  have eq : FundamentalGroup.mapOfEq p (rfl : p w = p w) = FundamentalGroup.map p w := by
    ext a
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  have same : H = pointedSubgroup p w := by rw [eq] at im; exact im.symm
  subst same
  exact h

end SurfaceConcordance.Band
