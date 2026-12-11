import SurfaceConcordance.MoveAdapt

/-! A geometric loop specified independently of any cover, chart, or move.
Its radial path has the original linear parametrization in the given band. -/
noncomputable section
namespace SurfaceConcordance.Band
open Geometric Filter Topology Set
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {f : C(S,X)}

open CategoryTheory
variable {M W E : Type*} [TopologicalSpace M] [TopologicalSpace W] [TopologicalSpace E]
    (e : C(M × ℝ,X)) (b : Cylinder → M) (i : C(X,W)) (f : C(S,X))
    {x : W} (s : S) (a : Path x (i (f s)))

def basedLoop {x y : W} (u v : Path x y) : FundamentalGroup W x :=
  .of (FundamentalGroupoid.fromPath ⟦u⟧ ≫ inv (FundamentalGroupoid.fromPath ⟦v⟧))

/-- A positive turn around the given band core, with the initial base
path followed by a path in S, then the inward radial segment. -/
def IsCore (t : FundamentalGroup W x) : Prop :=
  ∃ (z : S) (η : Path s z) (r : Path (i (f z)) (i (e (b (0,0),0))))
    (c : Path (i (e (b (0,0),0))) (i (e (b (0,0),0)))),
    (∀ u, r u = i (e (b (0,1-u.val),0))) ∧
    (∀ u, c u = i (e (b (((u.val/2:ℝ) : UnitAddCircle),0),0))) ∧
    let k := (a.trans (η.map (i.comp f).continuous)).trans r
    t = basedLoop (k.trans c) k

theorem NeatBand.core_exists [PathConnectedSpace S] [ChartedSpace (Euc 3) M]
    (h : NeatBand b (trace e f)) :
    ∃ t, IsCore e b i f s a t := by
  have edge : ((0,1) : Cylinder) ∈ strip := ⟨mem_univ _,by norm_num,le_rfl⟩
  obtain ⟨z,hz⟩ := (h.seam _ edge).mpr (Or.inr rfl)
  let η := PathConnectedSpace.somePath s z
  let r : Path (i (f z)) (i (e (b (0,0),0))) :=
    { toFun := fun u => i (e (b (0,1-u.val),0))
      continuous_toFun := i.continuous.comp (e.continuous.comp
        ((h.cont.comp_continuous (f:=fun u : I => ((0,1-u.val) : Cylinder))
          (by fun_prop) (by
            intro u
            exact ⟨mem_univ _,by dsimp; linarith [u.property.2],by dsimp; linarith [u.property.1]⟩)).prodMk
          continuous_const))
      source' := by simpa using congrArg i hz.symm
      target' := by simp }
  have turn : b (half,0) = b (0,0) := by
    apply (h.fib _ ⟨mem_univ _,by norm_num,by norm_num⟩ _
      ⟨mem_univ _,by norm_num,by norm_num⟩).mpr
    right
    simp [twist,half_add_half]
  let c : Path (i (e (b (0,0),0))) (i (e (b (0,0),0))) :=
    { toFun := fun u => i (e (b (((u.val/2:ℝ):UnitAddCircle),0),0))
      continuous_toFun := i.continuous.comp (e.continuous.comp
        ((h.cont.comp_continuous (f:=fun u : I => (((u.val/2:ℝ):UnitAddCircle), (0:ℝ)))
          (by fun_prop) (fun _ => ⟨mem_univ _,by norm_num,by norm_num⟩)).prodMk continuous_const))
      source' := by simp
      target' := by change i (e (b (half,0),0)) = _; rw [turn] }
  exact ⟨_,z,η,r,c,fun _ => rfl,fun _ => rfl,rfl⟩

theorem trans_proj (p : C(E,W)) {x y z : E} {u v w : W} {k : Path x y} {l : Path y z}
    {m : Path u v} {n : Path v w} (h : ∀ t, p (k t) = m t) (g : ∀ t, p (l t) = n t) :
    ∀ t, p ((k.trans l) t) = (m.trans n) t := by
  intro t
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact h _
  · exact g _

theorem path_end_eq {x y z : W} {k : Path x y} {l : Path x z} (h : y = z)
    (g : ∀ t, k t = l t) :
    FundamentalGroupoid.fromPath ⟦k⟧ ≫ eqToHom (congrArg FundamentalGroupoid.mk h) =
      FundamentalGroupoid.fromPath ⟦l⟧ := by
  subst z
  rw [eqToHom_refl,Category.comp_id,show k = l from Path.ext (funext g)]

theorem project_label [PathConnectedSpace E] (p : C(E,W)) {v y z : E} {w : W}
    (h : p y = p z) (k : Path v y) (l : Path v z) (u a : Path (p v) w)
    (hk : ∀ r, p (k r) = u r) (hl : ∀ r, p (l r) = a r) :
    fiberPairLabel p v y z h = label (pointedSubgroup p v) (basedLoop u a) := by
  have hw : w = p z := a.target.symm.trans ((hl 1).symm.trans (congrArg p l.target))
  subst w
  have eq := path_end_eq (k:=k.map p.continuous) (l:=u) h hk
  have ea : l.map p.continuous = a := Path.ext (funext hl)
  rw [fiberPairLabel_eq_of_paths p v h k l]
  apply congrArg (label _)
  apply End.ext
  change FundamentalGroupoid.fromPath ⟦k.map p.continuous⟧ ≫ eqToHom (congrArg FundamentalGroupoid.mk h) ≫
    inv (FundamentalGroupoid.fromPath ⟦l.map p.continuous⟧) = _
  rw [← Category.assoc,eq,ea]
  rfl

theorem Scale.inv_segment (u : Scale) (one : u 1 = 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    u (u.back t) = t ∧ ContinuousAt u.back t := by
  have bel : t ∈ Icc (u 0) (u 1) := by rwa [u.zero,one]
  obtain ⟨y,_,rfl⟩ := intermediate_value_Icc zero_le_one u.smooth.continuous.continuousOn bel
  exact ⟨congrArg u (u.inv y),(u.localInv _).1.continuousAt⟩

def inward (u : Scale) (one : u 1 = 1) : Path (Patch.base (0,0)) (center 0) where
  toFun r := (0,0,u.back (1-r.val),0)
  continuous_toFun := by
    have hb : Continuous (fun r : I => u.back (1-r.val)) :=
      continuous_iff_continuousAt.mpr fun r =>
        (u.inv_segment one _ (show (1-r.val) ∈ Icc (0:ℝ) 1 from
          ⟨by linarith [r.property.2],by linarith [r.property.1]⟩)).2.comp
          (f:=fun r : I => 1-r.val) (by fun_prop)
    exact continuous_const.prodMk (continuous_const.prodMk (hb.prodMk continuous_const))
  source' := by
    have b : u.back 1 = 1 := by simpa only [one] using u.inv 1
    simp [b,Patch.base]
  target' := by
    have b : u.back 0 = 0 := by simpa only [u.zero] using u.inv 0
    simp [b,center]

end SurfaceConcordance.Band


