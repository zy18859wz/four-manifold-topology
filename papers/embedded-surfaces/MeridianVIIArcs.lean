import MeridianVIIAngular
/-! The two polar arcs and both components of their intersection, with
specified based fibers and contractions for use in the integral sign calculation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open Set Function Topology ContinuousMap Real
namespace EmbeddedSurfaces.Geometry.MeridianBoundary.Arcs
variable (S : Type) [TopologicalSpace S]

def U : Set (S × Circle) := {p | p.2 ≠ -1}
def V : Set (S × Circle) := {p | p.2 ≠ 1}
abbrev W := ↥(U S ∩ V S)
theorem openU : IsOpen (U S) := isOpen_ne_fun continuous_snd continuous_const
theorem openV : IsOpen (V S) := isOpen_ne_fun continuous_snd continuous_const
omit [TopologicalSpace S] in
theorem cover : U S ∪ V S=univ := by
  apply eq_univ_of_forall
  intro p; by_cases h : p.2=1
  · left; change p.2≠-1; rw [h]; intro e; exact (by norm_num : (1:ℂ)≠ -1) (congrArg Subtype.val e)
  · exact Or.inr h

private lemma arg_negunit : ((-1 : Circle):ℂ).arg=π := Complex.arg_neg_one
private theorem avoid {z : Circle} (h : z≠ -1) : (z:ℂ)∈Complex.slitPlane :=
  Complex.mem_slitPlane_iff_arg.mpr ⟨fun e => h (Circle.arg_eq_arg.mp (e.trans arg_negunit.symm)),z.coe_ne_zero⟩
private theorem expPi : Circle.exp π= -1 := arg_negunit ▸ Circle.exp_arg (-1)
private def aLog : C(U S,ℝ) :=
  ⟨fun x => (x.val.2:ℂ).arg,Complex.continuousOn_arg.comp_continuous (continuous_subtype_val.comp
    (continuous_snd.comp continuous_subtype_val)) (fun x => avoid x.2)⟩
private def bLog : C(V S,ℝ) := by
  let neg : C(V S,Circle) := ⟨fun x => -x.val.2,by fun_prop⟩
  have n (x : V S) : ((neg x):ℂ) ∈ Complex.slitPlane :=
    avoid (fun h => x.property (neg_injective h))
  exact ⟨fun x => ((neg x):ℂ).arg+π,
    (Complex.continuousOn_arg.comp_continuous (continuous_subtype_val.comp neg.continuous) n).add continuous_const⟩

def sectionAt (z : Circle) : C(S,S × Circle) := (ContinuousMap.id S).prodMk (ContinuousMap.const S z)
private def straight {T : Set (S × Circle)} (L : C(T,ℝ)) (hl : ∀ p,Circle.exp (L p)=p.val.2) :
    (ContinuousMap.subtypeVal T).Homotopy ((sectionAt S 1).comp (ContinuousMap.fst.comp (ContinuousMap.subtypeVal T))) where
  toFun w := (w.2.val.1,Circle.exp ((1-w.1.val)*L w.2))
  continuous_toFun := by fun_prop
  map_zero_left p := by simp [hl]
  map_one_left p := by simp [sectionAt]
def U_contract := straight S (aLog S) (fun p => Circle.exp_arg p.val.2)
def V_contract := straight S (bLog S) (fun p => by
  change Circle.exp (((-p.val.2:Circle):ℂ).arg+π)=p.val.2
  rw [Circle.exp_add,Circle.exp_arg,expPi]; simp)

def angle : C(W S,ℝ) := (aLog S).comp (ContinuousMap.inclusion inter_subset_left)
theorem angle_lo (w : W S) : -π < angle S w := Complex.neg_pi_lt_arg _
theorem angle_hi (w : W S) : angle S w < π :=
  lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi (avoid w.2.1))
theorem angle_ne (w : W S) : angle S w≠0 := fun h => w.2.2 (Circle.arg_eq_zero.mp h)
def piece (positive : Bool) : Set (W S) := if positive then {w | 0<angle S w} else {w | angle S w<0}
theorem open_piece (p : Bool) : IsOpen (piece S p) := by
  cases p <;> simp only [piece,Bool.false_eq_true,ite_false,ite_true] <;> apply isOpen_lt <;> fun_prop
theorem pieces_cover : piece S true ∪ piece S false=univ := by
  apply eq_univ_of_forall
  intro w
  exact (lt_or_gt_of_ne (angle_ne S w)).elim Or.inr Or.inl
theorem pieces_disjoint : Disjoint (piece S true) (piece S false) :=
  by
  apply disjoint_left.mpr
  intro w hp hn
  exact (not_lt_of_gt (show 0<angle S w from hp)) (show angle S w<0 from hn)
def poleAngle (positive : Bool) : ℝ := if positive then π/2 else -(π/2)
private def interval (positive : Bool) := if positive then Ioo 0 π else Ioo (-π) 0
private theorem pole_mem (p : Bool) : poleAngle p∈interval p := by
  cases p <;> simp [interval,poleAngle] <;> linarith [Real.pi_pos]
private theorem arc_mem (p : Bool) (w : piece S p) : angle S w.val∈interval p := by
  cases p
  · exact ⟨angle_lo S _,w.property⟩
  · exact ⟨w.property,angle_hi S _⟩
private theorem values (p : Bool) {t : ℝ} (ht : t∈interval p) :
    -π<t ∧ t<π ∧ t≠0 := by
  cases p
  · change -π<t ∧ t<0 at ht
    exact ⟨ht.1,ht.2.trans Real.pi_pos,ht.2.ne⟩
  · change 0<t ∧ t<π at ht
    exact ⟨(neg_lt_zero.mpr Real.pi_pos).trans ht.1,ht.2,ht.1.ne'⟩
private theorem exp_avoids (p : Bool) {t : ℝ} (ht : t∈interval p) :
    Circle.exp t≠ -1 ∧ Circle.exp t≠1 := by
  obtain ⟨lo,hi,nz⟩ := values p ht
  have ha := Circle.arg_exp lo hi.le
  refine ⟨fun e => hi.ne ?_, fun e => nz ?_⟩
  · exact ha.symm.trans ((congrArg (fun z : Circle => (z:ℂ).arg) e).trans arg_negunit)
  · exact ha.symm.trans (Circle.arg_eq_zero.mpr e)
def halfSection (p : Bool) : C(S,W S) :=
  ⟨fun x => ⟨(x,Circle.exp (poleAngle p)),exp_avoids p (pole_mem p)⟩,by fun_prop⟩
def base : C(W S,S) := ContinuousMap.fst.comp (ContinuousMap.subtypeVal _)
private def interpolate (p : Bool) (w : unitInterval × piece S p) := (1-w.1.val)*angle S w.2.val+w.1.val*poleAngle p
private theorem interp_mem (p : Bool) (w : unitInterval × piece S p) : interpolate S p w∈interval p := by
  have convex : Convex ℝ (interval p) := by cases p <;> apply convex_Ioo
  exact convex (arc_mem S p w.2) (pole_mem p) (sub_nonneg.mpr w.1.2.2) w.1.2.1 (sub_add_cancel ..)

def piece_contract (p : Bool) : (ContinuousMap.subtypeVal (piece S p)).Homotopy
    ((halfSection S p).comp ((base S).comp (ContinuousMap.subtypeVal (piece S p)))) where
  toFun w := ⟨(w.2.val.val.1,Circle.exp (interpolate S p w)),exp_avoids p (interp_mem S p w)⟩
  continuous_toFun := by apply Continuous.subtype_mk; unfold interpolate; fun_prop
  map_zero_left w := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · change Circle.exp (interpolate S p (0,w))=w.val.val.2
      simp [interpolate,angle,aLog]
  map_one_left w := by apply Subtype.ext; simp [interpolate,halfSection,base]

variable {S} (b : C(S,S))
def inversion : C(S × Circle,S × Circle) := ⟨fun p => (b p.1,p.2⁻¹),by fun_prop⟩
theorem invU : MapsTo (inversion b) (U S) (U S) := by
  intro p h bad
  change p.2⁻¹= -1 at bad
  exact h (by simpa using congrArg Inv.inv bad)
theorem invV : MapsTo (inversion b) (V S) (V S) := by
  intro p h bad; exact h (inv_eq_one.mp bad)
def invOverlap : C(W S,W S) :=
  ⟨((invU b).inter_inter (invV b)).restrict,(inversion b).continuous.restrict _⟩
theorem inv_half (p : Bool) : (invOverlap b).comp (halfSection S p)=(halfSection S (!p)).comp b := by
  ext x : 1
  apply Subtype.ext; apply Prod.ext
  · rfl
  · change (Circle.exp (poleAngle p))⁻¹=Circle.exp (poleAngle (!p))
    rw [←Circle.exp_neg]; cases p <;> simp [poleAngle]
end EmbeddedSurfaces.Geometry.MeridianBoundary.Arcs
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.Arcs.piece_contract
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.Arcs.inv_half
