import SurfaceConcordance.SevenTwist
import SurfaceConcordance.BlockFold

/-! The closed regular neighbourhood model. Over one circuit both
the radial and transverse coordinates are reversed. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Geometric Set Topology
open Klein (Ann Mobius V reflect rim)
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def boxFlip : Klein.Flip (I × Width) :=
  ⟨fun x => (reflect.d x.1,revW x.2),fun x => Prod.ext (reflect.inv _) (revW_revW _),
    (reflect.cont.comp continuous_fst).prodMk (revW_cont.comp continuous_snd)⟩

abbrev Box := boxFlip.Total
abbrev Flat := Ann × Width
def boxQ : C(Flat,Box) :=
  ⟨fun x => boxFlip.q ((x.1.1,x.2),x.1.2),boxFlip.continuous_q.comp (by fun_prop)⟩
theorem boxQ_onto : Function.Surjective boxQ := by
  intro x
  obtain ⟨⟨⟨t,w⟩,u⟩,rfl⟩ := boxFlip.surj x
  exact ⟨((t,u),w),rfl⟩

def rotateBox (x : Flat) : Flat := (reflect.turn x.1,revW x.2)
theorem box_turn (x) : boxQ (rotateBox x) = boxQ x := boxFlip.q_turn ((x.1.1,x.2),x.1.2)

theorem box_eq (x y : Flat) :
    boxQ x = boxQ y ↔ y = x ∨ y = rotateBox x := by
  change boxFlip.q ((x.1.1,x.2),x.1.2) = boxFlip.q ((y.1.1,y.2),y.1.2) ↔ _
  rw [boxFlip.eq]
  constructor
  · rintro (h|h)
    · obtain ⟨⟨a,b⟩,c⟩ := And.intro (Prod.mk.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
      exact .inl (Prod.ext (Prod.ext a c) b)
    · have k : ((y.1.1,y.2),y.1.2) =
          ((reflect.d x.1.1,revW x.2),x.1.2+Band.half) := h
      obtain ⟨⟨a,b⟩,c⟩ := And.intro (Prod.mk.inj (Prod.mk.inj k).1) (Prod.mk.inj k).2
      exact .inr (Prod.ext (Prod.ext a c) b)
  · rintro (rfl|rfl)
    · exact .inl rfl
    · exact .inr rfl

def boxBase : C(Box,Mobius) := boxFlip.induce reflect .fst (fun _ => rfl)
def boxMid : C(Box,Box) := boxFlip.induce boxFlip
  ⟨fun z => (middle z.1,z.2),(middle.continuous.comp continuous_fst).prodMk continuous_snd⟩
  (fun x => Prod.ext (middle_flip _) rfl)
def boxOut : C(Flat,Box) := boxQ.comp ⟨fun x => ((flank x.1.1,x.1.2),x.2),by unfold flank; fun_prop⟩
theorem base_mid (x) : boxBase (boxMid x) = shrink (boxBase x) := by
  obtain ⟨p,rfl⟩ := boxQ_onto x
  rfl
theorem base_out (x) : boxBase (boxOut x) = outer x.1 := rfl
theorem mid_inj : Function.Injective boxMid := by
  apply boxFlip.induce_injective
  intro x y h
  change (middle x.1,x.2) = (middle y.1,y.2) at h
  have e : 1/4 + (x.1:ℝ)/2 = 1/4 + (y.1:ℝ)/2 := congrArg (fun z : I × Width => z.1.val) h
  exact Prod.ext (Subtype.ext (by linarith only [e])) (Prod.mk.inj h).2

theorem out_inj : Function.Injective boxOut := by
  intro a b h
  have k : a.1 = b.1 := outer_inj (congrArg boxBase h)
  rcases (box_eq ((flank a.1.1,a.1.2),a.2) ((flank b.1.1,b.1.2),b.2)).mp h with e|e
  · exact Prod.ext k (Prod.mk.inj e).2.symm
  · have l : (1-b.1.1.val)/4 = 1-(1-a.1.1.val)/4 :=
      congrArg (fun z : Flat => z.1.1.val) e
    linarith only [l,a.1.1.property.1,b.1.1.property.1]

theorem box_join (u : Cycle) (w : Width) : boxMid (boxQ ((0,u),w)) = boxOut ((0,u),w) := by
  have e : middle 0 = flank 0 := by
    apply Subtype.ext
    change (1/4:ℝ)+0/2 = (1-0)/4
    norm_num
  change boxQ ((middle 0,u),w) = boxQ ((flank 0,u),w)
  rw [e]
theorem box_rim (u : Cycle) (w : Width) : boxQ ((0,u),w) = boxOut ((1,u),w) := by
  have e : flank 1 = 0 := by
    apply Subtype.ext
    change ((1:ℝ)-1)/4 = 0
    norm_num
  change boxQ _ = boxQ ((flank 1,u),w)
  rw [e]

theorem box_cross {p : Box} {x : Flat} (e : boxMid p = boxOut x) :
    x.1.1 = 0 ∧ p = boxQ ((0,x.1.2),x.2) := by
  have k := congrArg boxBase e
  rw [base_mid,base_out] at k
  have eq := (intersection_outer k).1
  refine ⟨eq,mid_inj ?_⟩
  rw [e,box_join]
  exact congrArg boxOut (Prod.ext (Prod.ext eq rfl) rfl)

theorem box_union (z : Box) : z ∈ range boxMid ∨ z ∈ range boxOut := by
  obtain ⟨⟨⟨t,u⟩,w⟩,rfl⟩ := boxQ_onto z
  have first (r : I) (v : Cycle) (d : Width) (hr : r.val ≤ 1/4) :
      boxQ ((r,v),d) ∈ range boxOut := by
    let s : I := ⟨1-4*r.val,by constructor <;> linarith [r.property.1]⟩
    have e : flank s = r := by
      apply Subtype.ext
      change (1-(1-4*r.val))/4 = r.val
      ring
    exact ⟨((s,v),d),congrArg boxQ (Prod.ext (Prod.ext e rfl) rfl)⟩
  by_cases a : t.val ≤ 1/4
  · exact .inr (first _ _ _ a)
  by_cases b : 3/4 ≤ t.val
  · right
    rw [← box_turn]
    exact first _ _ _ (by change 1-t.val ≤ 1/4; linarith)
  let s : I := ⟨2*t.val-1/2,by constructor <;> linarith⟩
  have e : middle s = t := by
    apply Subtype.ext
    change 1/4+(2*t.val-1/2)/2 = t.val
    ring
  refine .inl ⟨boxQ ((s,u),w),?_⟩
  change boxQ ((middle s,u),w) = boxQ ((t,u),w)
  rw [e]

end SurfaceConcordance.GraphBuild.Cyclic
