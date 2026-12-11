import SurfaceConcordance.SevenWidth

/-! Widen the slope-n band in the actual twisted interval bundle.
The normal parameter reverses under the half-turn. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann V reflect joint torus arc)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Before passing to the quotient the transverse displacement is
translation of the second coordinate of the slope-n arc. -/
def wideRep (n : ℤ) : C(Ann × Width, Ann × Cycle) :=
  ⟨fun p => ((p.1.1,(arc n p.1.1).2 + ang p.2.val),p.1.2),by fun_prop⟩

theorem wideRep_inj (n : ℤ) : Function.Injective (wideRep n) := by
  rintro ⟨⟨r,u⟩,w⟩ ⟨⟨s,t⟩,v⟩ e
  have er : r = s := congrArg (fun a => a.1.1) e
  have eu : u = t := congrArg Prod.snd e
  subst s t
  have ea : (arc n r).2 + ang w.val = (arc n r).2 + ang v.val :=
    congrArg (fun a => a.1.2) e
  have bound (z : Width) : z.val ∈ Ico (-1/2:ℝ) (-1/2+1) := by
    constructor <;> linarith [z.property.1,z.property.2]
  exact Prod.ext rfl (Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=1)
    (bound w) (bound v)).mp (add_left_cancel ea)))

theorem wideRep_turn (n : ℤ) (a : Ann) (w : Width) :
    wideRep n (reflect.turn a,revW w) = joint.turn (wideRep n (a,w)) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change (arc n (reflect.d a.1)).2 + ((-w.val : ℝ) : Cycle) =
    -((arc n a.1).2 + (w.val : Cycle))
  rw [Klein.arc_compatible,AddCircle.coe_neg,neg_add]
  rfl

def wideV (n : ℤ) : C(Ann × Width,V) :=
  ⟨joint.q ∘ wideRep n,joint.continuous_q.comp (wideRep n).continuous⟩

theorem wideV_eq (n : ℤ) (a b : Ann) (w v : Width) :
    wideV n (a,w) = wideV n (b,v) ↔
      (b = a ∧ v = w) ∨ (b = reflect.turn a ∧ v = revW w) := by
  change joint.q (wideRep n (a,w)) = joint.q (wideRep n (b,v)) ↔ _
  rw [joint.eq,← wideRep_turn,(wideRep_inj n).eq_iff,(wideRep_inj n).eq_iff]
  refine or_congr ?_ ?_ <;> exact ⟨Prod.mk.inj,fun p => Prod.ext p.1 p.2⟩

theorem wideV_turn (n : ℤ) (a : Ann) (w : Width) :
    wideV n (reflect.turn a,revW w) = wideV n (a,w) :=
  ((wideV_eq n _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)).symm

theorem wideV_zero (n : ℤ) (a : Ann) :
    wideV n (a,zeroW) = Klein.band n (reflect.q a) := by
  change joint.q ((a.1,(arc n a.1).2 + ((0:ℝ):Cycle)),a.2) = joint.q (arc n a.1,a.2)
  rw [AddCircle.coe_zero,add_zero]
  rfl

theorem wideV_edge (n : ℤ) (u : Cycle) (w : Width) :
    wideV n ((0,u),w) = sideAnn (crossW w,u) := by
  change joint.q ((0,((((n:ℝ)*0:ℝ)):Cycle) + ang w.val),u) =
    joint.q ((0,longitude (crossW w)),u)
  rw [longitude_crossW,mul_zero,AddCircle.coe_zero,zero_add]

theorem wideV_face (n : ℤ) (a : Ann) (w : Width) :
    wideV n (a,w) ∈ range torus ↔ a.1 = 0 ∨ a.1 = 1 := by
  constructor
  · rintro ⟨⟨x,u⟩,e⟩
    rcases (joint.eq ((0,x),u) (wideRep n (a,w))).mp e with he|he
    · exact .inl (congrArg (fun z => z.1.1) he)
    · have hr : a.1 = unitInterval.symm 0 := congrArg (fun z => z.1.1) he
      exact .inr (hr.trans unitInterval.symm_zero)
  · rintro (h|h)
    · rw [show a = (0,a.2) from Prod.ext h rfl,wideV_edge]
      exact ⟨parallels (crossW w,a.2),rfl⟩
    · have ht : reflect.turn a = (0,a.2 + Band.half) := by
        refine Prod.ext ?_ rfl
        change unitInterval.symm a.1 = 0
        rw [h,unitInterval.symm_one]
      rw [← wideV_turn n a w,ht,wideV_edge]
      exact ⟨parallels (crossW (revW w),a.2+Band.half),rfl⟩

theorem wideV_in_Q_iff (n : ℤ) (a : Ann) (w : Width) :
    includeV (wideV n (a,w)) ∈ range includeQ ↔ a.1 = 0 ∨ a.1 = 1 := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨z,_,e⟩ := (attach.cross p _).mp (duplicate.inj_left h)
    exact (wideV_face n a w).mp ⟨parallels z,e⟩
  · rintro (h|h)
    · rw [show a = (0,a.2) from Prod.ext h rfl,wideV_edge]
      exact ⟨_,seam_eq _⟩
    · have ht : reflect.turn a = (0,a.2 + Band.half) := by
        refine Prod.ext ?_ rfl
        change unitInterval.symm a.1 = 0
        rw [h,unitInterval.symm_one]
      rw [← wideV_turn n a w,ht,wideV_edge]
      exact ⟨_,seam_eq _⟩

end SurfaceConcordance.GraphBuild.Cyclic
