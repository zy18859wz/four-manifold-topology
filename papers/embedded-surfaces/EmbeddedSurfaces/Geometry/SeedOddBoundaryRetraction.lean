import EmbeddedSurfaces.Geometry.SeedVerticalAnnuli
/-! The exceptional circle in the odd page admits an explicit retraction.
Along its positive gap the real coordinate increases from zero to one. It
is integral on every port, so reducing modulo one descends to the page. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.OddBoundaryRetraction
open ProductMarking HeightBall PageGaps PagePerimeter PerimeterArcs BoundaryCircles
private def first (r : ℕ) := right (2*r+1) (4*r)
private def last (r : ℕ) := left (2*r+1) (4*r+1)
private theorem dist (r : ℕ) : 0<last r-first r := sub_pos.mpr (separated (Nat.lt_succ_self _))

private def height (r : ℕ) (q : Square) : ℝ :=
  max 0 (min 1 ((1+q.val.1-first r)/(last r-first r)))

private theorem port_zero (r : ℕ) (i : Fin (2*r+1)) (b : Bool) (t : unitInterval) :
    ((height r (port i b t):ℝ) : Clock)=0 := by
  let k:=slot i b
  have maxk : k≤4*r+1 := by have := slot_lt i b; dsimp [k]; omega
  obtain ⟨a,z⟩:=tag_bounds i b t
  change left _ k ≤ _ at a
  change _ ≤ right _ k at z
  by_cases e : k=4*r+1
  · have low : last r≤1+(port i b t).val.1 := by simpa only [e,last,tag] using a
    have one : 1≤(1+(port i b t).val.1-first r)/(last r-first r) :=
      (one_le_div (dist r)).mpr (by linarith)
    simp [height,min_eq_left one,AddCircle.coe_period]
  · have up : 1+(port i b t).val.1 ≤first r := by
      rcases (show k≤4*r by omega).lt_or_eq with h|h
      · exact z.trans ((separated (g:=2*r+1) h).trans (mark_bounds (show 4*r<2*(2*r+1) by omega)).2.1).le
      · simpa only [h,first,tag] using z
    have neg : (1+(port i b t).val.1-first r)/(last r-first r) ≤0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr up) (dist r).le
    simp [height,max_eq_left ((min_le_right _ _).trans neg)]

def detect (r : ℕ) : C(Page (2*r+1),Clock) where
  toFun := Quotient.lift (fun q => (height r q : Clock)) (by
    rintro x y (rfl|⟨i,b,t,rfl,rfl⟩)
    · rfl
    · rw [port_zero,port_zero])
  continuous_toFun := by
    apply continuous_quot_lift
    exact (AddCircle.continuous_mk' (1:ℝ)).comp (show Continuous (height r) by unfold height; fun_prop)

theorem on_gap (r : ℕ) (t : unitInterval) : detect r (oddGap r t).val=(t.val : Clock) := by
  apply congrArg ((↑) : ℝ → Clock)
  change height r (gap (2*r+1) (slot (lastDisk r) false) _ t) = t.val
  have x : 1+(gap (2*r+1) (slot (lastDisk r) false) (by rw [(last_slots r).1]; omega) t).val.1 =
      first r+t.val*(last r-first r) := by
    change 1+(((ProductMarking.position (slot (lastDisk r) false):ℝ)+1+
      t.val*((ProductMarking.position (slot (lastDisk r) false+1):ℝ)-1-(ProductMarking.position (slot (lastDisk r) false)+1)))/(16*radius (2*r+1)))=_
    rw [(last_slots r).1]; unfold first last left right; ring
  unfold height; rw [x,add_sub_cancel_left,mul_div_cancel_right₀ _ (dist r).ne',min_eq_right t.property.2,max_eq_right t.property.1]

/-- The actual inclusion of the positively parametrized second circle has
a continuous left inverse on all of the page. -/
theorem left_inverse (r : ℕ) (z : Clock) : detect r (oddCircle r z).val=z := by
  let v:=AddCircle.equivIco (1:ℝ) 0 z
  have v₁ : v.val<1 := by simpa using v.property.2
  let t : unitInterval:=⟨v.val,v.property.1,v₁.le⟩
  have ez : (t.val : Clock)=z := AddCircle.coe_equivIco
  rw [←ez]
  change detect r (circleOf _ (odd_closes r) (t.val : Clock)).val=_
  rw [circleOf_at _ _ t v₁,on_gap]

theorem on_component (r : ℕ) (z : Clock) :
    detect r ((VerticalAnnuli.boundary (2*r+1) (by omega)) (VerticalAnnuli.second r,z)).val=z := by
  let v:=AddCircle.equivIco (1:ℝ) 0 z
  have v₁ : v.val<1 := by simpa using v.property.2
  let t : unitInterval:=⟨v.val,v.property.1,v₁.le⟩
  let i : ArcFibers.Index (2*r+1) := ⟨4*r+1,by omega⟩
  have sp : (2*r+1)%2=1 ∧ i.val+1=2*(2*r+1) := by dsimp [i]; omega
  have C : CircuitIndex.color (2*r+1) i=VerticalAnnuli.second r := by simp [CircuitIndex.color,sp,VerticalAnnuli.second]
  have P : phase (2*r+1) i t=t.val := by
    simp [phase,CircuitIndex.rank,CircuitIndex.special,sp,C,CircuitIndex.length,VerticalAnnuli.second]
  have e := equivalence_arc (2*r+1) (by omega) i t
  have ez : (t.val : Clock)=z := AddCircle.coe_equivIco
  rw [C,P,ez] at e
  rw [←e]
  change detect r ((sideEquiv _).symm ((equivalence _ _).symm ((equivalence _ _) _))).val=_
  rw [Homeomorph.symm_apply_apply,show arc (2*r+1) (by omega) i t=sideEquiv _ (oddGap r t) from PerimeterComponents.exceptional r t,
    Homeomorph.symm_apply_apply,on_gap,ez]

end EmbeddedSurfaces.Geometry.Seed.OddBoundaryRetraction
#print axioms EmbeddedSurfaces.Geometry.Seed.OddBoundaryRetraction.left_inverse
#print axioms EmbeddedSurfaces.Geometry.Seed.OddBoundaryRetraction.on_component
