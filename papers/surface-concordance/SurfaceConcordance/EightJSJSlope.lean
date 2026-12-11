import SurfaceConcordance.EightJSJSpin

/-! Both regular fibre parametrizations in the *same* torus coordinates.
The translations come from the two global actions on the closed pieces. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def outsideProduct : (↥outside × Cycle) ≃ₜ ↥(range piece) := piece_closed.isEmbedding.toHomeomorph

def outerSpin : Spin ↥(range piece) where
  act := ⟨fun z => outsideProduct (straightforward.act (z.1,outsideProduct.symm z.2)),
    outsideProduct.continuous.comp (straightforward.act.continuous.comp
      (continuous_fst.prodMk (outsideProduct.symm.continuous.comp continuous_snd)))⟩
  zero x := by change outsideProduct (straightforward.act (0,_)) = _
               rw [straightforward.zero,Homeomorph.apply_symm_apply]
  add a b x := by
    change outsideProduct (straightforward.act (a+b,outsideProduct.symm x)) =
      outsideProduct (straightforward.act (a,outsideProduct.symm
        (outsideProduct (straightforward.act (b,outsideProduct.symm x)))))
    rw [Homeomorph.symm_apply_apply,straightforward.add]
  short a x h := by
    have eq := congrArg outsideProduct.symm h
    change outsideProduct.symm (outsideProduct (straightforward.act (a,outsideProduct.symm x))) =
        outsideProduct.symm x at eq
    rw [Homeomorph.symm_apply_apply] at eq
    exact straightforward.short a _ eq

theorem outer_action (s : ↥outside) (u a : Cycle) :
    outerSpin.act (a,outsideProduct (s,u)) = outsideProduct (s,u+a) := by
  change outsideProduct (straightforward.act (a,outsideProduct.symm (outsideProduct (s,u)))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem outer_free (p : ↥(range piece)) (a : Cycle) (h : outerSpin.act (a,p) = p) : a = 0 := by
  obtain ⟨⟨s,u⟩,rfl⟩ := outsideProduct.surjective p
  rw [outer_action] at h
  exact add_eq_left.mp (congrArg Prod.snd (outsideProduct.injective h))

def onOuter (i : Bool) (z : Tor) := outsideProduct (rimBase i z.1,z.2)
def onInner (i : Bool) (z : Tor) : ↥other :=
  ⟨cut i z,(in_other (intoR (rimBase i z.1)) z.2).mpr ⟨(endpoint i,z.1),rfl⟩⟩

theorem onOuter_eq (i : Bool) (z : Tor) : (onOuter i z).val = cut i z := rfl

theorem onInner_by_copy (i : Bool) (u : Cycle) :
    ∃ (l : Bool) (t : I), ∀ x, onInner i (x,u) = copy l (port ((endpoint i,x),t)) := by
  unfold onInner
  simp only [cut,piece,ContinuousMap.comp_apply,ContinuousMap.coe_mk,fiber_eq,orbit]
  by_cases p : rep u ≤ 1/2
  · simp only [ite_eq_left p]
    exact ⟨false,clip (2*rep u),fun _ => rfl⟩
  · have h : rep u ≤ 1 := (rep_range u).2.le
    simp only [ite_eq_right p,ite_eq_left h]
    exact ⟨true,clip (2-2*rep u),fun _ => rfl⟩

theorem inner_action (i : Bool) (x u a : Cycle) :
    innerSpin.act (a,onInner i (x,u)) = onInner i (x+a,u) := by
  obtain ⟨l,t,eq⟩ := onInner_by_copy i u
  rw [eq,eq,spin_copy,acts_port]
  rfl

theorem outer_slope (i : Bool) (x u a : Cycle) :
    (outerSpin.act (a,onOuter i (x,u))).val = cut i (x,u+a) :=
  congrArg Subtype.val (outer_action (rimBase i x) u a)

theorem inner_slope (i : Bool) (x u a : Cycle) :
    (innerSpin.act (a,onInner i (x,u))).val = cut i (x+a,u) :=
  congrArg Subtype.val (inner_action i x u a)

theorem inner_rim_free (i : Bool) (z : Tor) (a : Cycle)
    (h : innerSpin.act (a,onInner i z) = onInner i z) : a = 0 := by
  have e : cut i (z.1+a,z.2) = cut i z := (inner_slope i z.1 z.2 a).symm.trans (congrArg Subtype.val h)
  exact add_eq_left.mp (congrArg Prod.fst (cut_unique e).2)

/-- Exactly one intersection on the actual common torus, for any
initial points of the two orbits. In the product coordinates they
are the two coordinate circles, even with the parametrizations fixed. -/
theorem slope_meeting (i : Bool) (x u y v : Cycle) :
    ∃! z : Cycle × Cycle,
      (outerSpin.act (z.1,onOuter i (x,u))).val = (innerSpin.act (z.2,onInner i (y,v))).val := by
  refine ⟨(v-u,x-y),?_,?_⟩
  · simp only [outer_slope,inner_slope]
    exact congrArg (cut i) (Prod.ext (by dsimp; abel) (by dsimp; abel))
  · rintro ⟨a,b⟩ h
    rw [outer_slope,inner_slope] at h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (cut_unique h).2
    exact Prod.ext (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h₂))
      (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h₁.symm))

end SurfaceConcordance.GraphBuild.Cut
