import EmbeddedSurfaces.Geometry.SeedSolid
import EmbeddedSurfaces.Geometry.SeedCycles
import Mathlib.Analysis.Convex.Contractible

/-! Cutting the solid along the vertical disks leaves a contractible
complement. The slit spine retracts onto the lower graph by collapsing
each surviving half of each upper semicircle to its adjacent end. -/
noncomputable section
open Set Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed
namespace Cut

def slitSpine (g : ℕ) : Set Plane := spine g ∩ slits g
abbrev Floor (g : ℕ) := ↥(floorOver g (slits g))

private theorem below {g : ℕ} (p : Floor g) (i : Fin g) (hx : p.val.1=center i) : p.val.2 ≤ -1 := by
  have h := p.property.1.2 i
  have hh := p.property.2 i
  have hy : p.val.2 < 1 := lt_of_not_ge fun hy => hh ⟨hx,hy⟩
  unfold hole at h; rw [hx] at h; simp at h
  rcases le_abs.mp h with hn | hn
  · linarith
  · linarith

private theorem slide_slits (g : ℕ) (p : Floor g) (t : unitInterval) :
    (slideHomotopy g (t,⟨p.val,p.property.1⟩)).val ∈ slits g := by
  intro i hi
  obtain ⟨hx,hy⟩ := hi
  have hh := below p i hx
  have env := (holes_iff g p.val.1 p.val.2).mp p.property.1.2
  rw [abs_of_nonpos (by linarith)] at env
  have hn : 0 ≤ envelope g p.val.1 := by
    induction g with
    | zero => rfl
    | succ g ih => exact le_max_of_le_right (Real.sqrt_nonneg _)
  change 1 ≤ (1-t.val)*p.val.2+t.val*max (-(envelope g p.val.1)) (min p.val.2 (envelope g p.val.1)) at hy
  rw [min_eq_left (by linarith),max_eq_left (by linarith)] at hy
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) (show p.val.2 ≤ 0 by linarith),
    mul_nonpos_of_nonneg_of_nonpos t.property.1 (neg_nonpos.mpr hn)]

def ontoSlitSpine (g : ℕ) : C(Floor g,slitSpine g) where
  toFun q := ⟨(retractSpine g ⟨q.val,q.property.1⟩).val,(retractSpine g ⟨q.val,q.property.1⟩).property,
    slide_slits g q 1⟩
  continuous_toFun := by
    have c : Continuous (fun q : Floor g => (⟨q.val,q.property.1⟩ : domain g)) := by fun_prop
    exact Continuous.subtype_mk (continuous_subtype_val.comp ((retractSpine g).continuous.comp c)) _

def intoFloor (g : ℕ) : C(slitSpine g,Floor g) := ⟨fun q => ⟨q.val,q.property.1.1,q.property.2⟩,by fun_prop⟩

def floorSlitSpineEquiv (g : ℕ) : HomotopyEquiv (Floor g) (slitSpine g) where
  toFun := ontoSlitSpine g
  invFun := intoFloor g
  left_inv := by
    apply Homotopic.symm
    refine ⟨{ toFun := fun q => ⟨(slideHomotopy g (q.1,⟨q.2.val,q.2.property.1⟩)).val,
      (slideHomotopy g (q.1,⟨q.2.val,q.2.property.1⟩)).property,slide_slits g q.2 q.1⟩
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := fun _ => rfl }⟩
    · apply Continuous.subtype_mk
      apply continuous_subtype_val.comp
      apply (slideHomotopy g).continuous.comp
      fun_prop
    · intro q; apply Subtype.ext
      exact congrArg (fun d : domain g => d.val) ((slideHomotopy g).map_zero_left ⟨q.val,q.property.1⟩)
  right_inv := by
    have h : (ontoSlitSpine g).comp (intoFloor g) = ContinuousMap.id (slitSpine g) := by
      apply ContinuousMap.ext
      intro p; apply Subtype.ext
      exact congrArg (fun d : domain g => d.val) (slide_fixes g 1 ⟨p.val,p.property.1⟩)
    rw [h]

private theorem env_nonneg (g : ℕ) (x : ℝ) : 0 ≤ envelope g x := by
  induction g with
  | zero => rfl
  | succ g h => exact h.trans (le_max_left ..)

private def distEdge (i : Fin g) (p : Plane) := min (max 0 (1-|p.1-center i|)) (max 0 p.2)
private def shift (i : Fin g) (p : Plane) :=
  if p.1 ≤ center i then -distEdge i p else distEdge i p

private theorem shift_cont (i : Fin g) : Continuous (fun q : slitSpine g => shift i q.val) := by
  have c : Continuous (fun q : slitSpine g => distEdge i q.val) := by unfold distEdge; fun_prop
  refine Continuous.if_le c.neg c (by fun_prop) continuous_const ?_
  intro q h
  have hy := below (intoFloor g q) i h
  change q.val.2 ≤ -1 at hy
  change -distEdge i q.val = distEdge i q.val
  simp [distEdge,max_eq_left (show q.val.2 ≤ 0 by linarith),min_eq_right (le_max_left ..)]

private theorem shift_lower (i : Fin g) (p : Plane) (h : p.2 ≤ 0) : shift i p=0 := by
  simp [shift,distEdge,max_eq_left h,min_eq_right (le_max_left ..)]

private def moveX (g : ℕ) (t : unitInterval) (p : Plane) := p.1+t.val*∑ i : Fin g, shift i p

private theorem moveX_cont (g : ℕ) : Continuous
    (fun p : unitInterval × slitSpine g => moveX g p.1 p.2.val) := by
  unfold moveX
  have hh (i : Fin g) := (shift_cont i).comp (continuous_snd (X := unitInterval) (Y := slitSpine g))
  fun_prop (disch := assumption)

private theorem moveX_lower (g : ℕ) (t : unitInterval) (p : Plane) (hy : p.2 ≤ 0) :
    moveX g t p=p.1 := by simp [moveX,fun i => shift_lower i p hy]

private theorem circle_bounds (i : Fin g) {p : Plane} (hz : hole i p = 0) :
    |p.1-center i| ≤ 1 := by
  rw [←abs_one,←sq_le_sq]; unfold hole at hz; nlinarith [sq_nonneg p.2]

private theorem upper_edge (i : Fin g) {p : Plane} (hy : 0 < p.2) (hz : hole i p=0) :
    distEdge i p = 1-|p.1-center i| := by
  have hh := circle_bounds i hz
  have h0 := abs_nonneg (p.1-center i)
  have ht := mul_nonneg h0 (sub_nonneg.mpr hh)
  have hd : (1-|p.1-center i|)^2 ≤ p.2^2 := by
    unfold hole at hz
    nlinarith [sq_abs (p.1-center i)]
  have hle : 1-|p.1-center i| ≤ p.2 := by
    simpa [abs_of_nonneg (sub_nonneg.mpr hh),abs_of_nonneg hy.le] using sq_le_sq.mp hd
  simp [distEdge,max_eq_right (sub_nonneg.mpr hh), max_eq_right hy.le,min_eq_left hle]

private theorem far_edge {i j : Fin g} (h : j ≠ i) {p : Plane} (hz : hole i p=0) : shift j p=0 := by
  have H := circle_bounds i hz
  have hfar : 1 ≤ |p.1-center j| := by
    rcases lt_or_gt_of_ne h with hl | hl
    · exact (show 1 ≤ p.1-center j by linarith [Cycles.gap hl,(abs_le.mp H).1]).trans (le_abs_self _)
    · exact (show 1 ≤ -(p.1-center j) by linarith [Cycles.gap hl,(abs_le.mp H).2]).trans (neg_le_abs _)
  simp [shift,distEdge,max_eq_left (sub_nonpos.mpr hfar),min_eq_left (le_max_left ..)]

private theorem upper_move (i : Fin g) (p : slitSpine g) (hy : 0 < p.val.2) (hz : hole i p.val=0) :
    ∃ e : ℝ, |e-center i|=1 ∧ ∀ t : unitInterval,
      |moveX g t p.val-center i| ≤ 1 ∧ moveX g t p.val ≠ center i ∧ moveX g 1 p.val=e := by
  let x := p.val.1
  let c := center i
  have hbound := abs_le.mp (circle_bounds i hz)
  have hn : x ≠ c := by
    intro he
    have hh := below (intoFloor g p) i he
    change p.val.2 ≤ -1 at hh
    linarith
  have hx (t : unitInterval) : moveX g t p.val = x+t.val*shift i p.val := by
    unfold moveX
    rw [Finset.sum_eq_single i]
    · intro j _ hji; exact far_edge hji hz
    · simp
  have hb := upper_edge i hy hz
  rcases lt_or_gt_of_ne hn with hl|hr
  · have hs : shift i p.val = -(1+(x-c)) := by
      rw [shift,if_pos hl.le,hb,abs_of_neg (sub_neg.mpr hl)]; ring
    refine ⟨c-1,by simp [c],fun t => ?_⟩
    simp only [hx,hs]
    have ha : 0 ≤ 1+(x-c) := by dsimp [x,c]; linarith
    have H₀ := mul_nonneg t.property.1 ha
    have H₁ := mul_nonneg (sub_nonneg.mpr t.property.2) ha
    refine ⟨abs_le.mpr ⟨?_,?_⟩,ne_of_lt ?_,?_⟩ <;> (try dsimp) <;> nlinarith
  · have hs : shift i p.val = 1-(x-c) := by rw [shift,if_neg (not_le_of_gt hr),hb,abs_of_pos (sub_pos.mpr hr)]
    refine ⟨c+1,by simp [c],fun t => ?_⟩
    simp only [hx,hs]
    have ha : 0 ≤ 1-(x-c) := by dsimp [x,c]; linarith
    have H₀ := mul_nonneg t.property.1 ha
    have H₁ := mul_nonneg (sub_nonneg.mpr t.property.2) ha
    refine ⟨abs_le.mpr ⟨?_,?_⟩,ne_of_gt ?_,?_⟩ <;> (try dsimp) <;> nlinarith

private theorem arc_mem (i : Fin g) {x : ℝ} (hb : |x-center i| ≤ 1) :
    (x,Real.sqrt (1-(x-center i)^2)) ∈ spine g := by
  apply (spine_description g _).2 (Or.inr ⟨i,?_⟩)
  have hs : (x-center i)^2 ≤ 1 := by
    nlinarith [sq_abs (x-center i),mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1+|x-center i| by positivity)]
  unfold hole; dsimp only
  rw [Real.sq_sqrt (sub_nonneg.mpr hs)]; ring

private theorem arc_height (i : Fin g) {x : ℝ} (hb : |x-center i| ≤ 1) :
    envelope g x=Real.sqrt (1-(x-center i)^2) := by
  simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using (arc_mem i hb).2.symm

private def move (g : ℕ) (t : unitInterval) (p : Plane) : Plane :=
  (moveX g t p, if p.2 ≤ 0 then p.2 else envelope g (moveX g t p))

private theorem move_cont (g : ℕ) : Continuous (fun p : unitInterval × slitSpine g => move g p.1 p.2.val) := by
  have hx := moveX_cont g
  have hy : Continuous (fun q : unitInterval × slitSpine g => q.2.val.2) := by fun_prop
  apply hx.prodMk
  refine Continuous.if_le hy ((envelope_continuous g).comp hx) hy continuous_const ?_
  rintro ⟨t,p⟩ (h : p.val.2=0)
  change p.val.2=envelope g (moveX g t p.val)
  rw [moveX_lower _ _ _ h.le]
  simpa [h] using p.property.1.2

private theorem move_stays (g : ℕ) (t : unitInterval) (p : slitSpine g) :
    move g t p.val ∈ slitSpine g := by
  by_cases hy : p.val.2 ≤ 0
  · simpa [move,moveX_lower _ _ _ hy,hy] using p.property
  have hp := lt_of_not_ge hy
  rcases (spine_description g p.val).mp p.property.1 with ⟨h,_⟩|⟨i,hi⟩
  · exact (hy h.le).elim
  obtain ⟨_,_,hh⟩ := upper_move i p hp hi
  obtain ⟨hb,hn,_⟩ := hh t
  have hpoint : move g t p.val = (moveX g t p.val,Real.sqrt (1-(moveX g t p.val-center i)^2)) := by
    simp [move,hy,arc_height i hb]
  rw [hpoint]
  refine ⟨arc_mem i hb,?_⟩
  intro j hj
  have he : moveX g t p.val=center j := hj.1
  rcases lt_trichotomy i j with h|rfl|h
  · linarith [(abs_le.mp hb).2,Cycles.gap h]
  · exact hn he
  · linarith [(abs_le.mp hb).1,Cycles.gap h]

private theorem move_end (g : ℕ) (p : slitSpine g) : (move g 1 p.val).2 ≤ 0 := by
  by_cases hy : p.val.2 ≤ 0
  · simpa [move,hy] using hy
  rcases (spine_description _ _).mp p.property.1 with ⟨h,_⟩|⟨i,hi⟩
  · exact (hy h.le).elim
  obtain ⟨e,he,hh⟩ := upper_move i p (lt_of_not_ge hy) hi
  obtain ⟨hb,_,hend⟩ := hh 1
  have hz : (e-center i)^2=1 := by rw [←sq_abs,he]; norm_num
  change (if p.val.2 ≤ 0 then p.val.2 else envelope g (moveX g 1 p.val)) ≤ 0
  rw [if_neg hy,arc_height i hb,hend,hz]; norm_num

private theorem lower_mem (g : ℕ) {x : ℝ} (hx : |x|≤radius g) :
    (x,-envelope g x) ∈ slitSpine g := by
  have H : (x,-envelope g x) ∈ spine g := by
    by_cases h : ∃ i : Fin g, |x-center i|≤1
    · obtain ⟨i,hi⟩ := h
      have hmem := arc_mem i hi
      apply (spine_description _ _).mpr (Or.inr ⟨i,?_⟩)
      rw [arc_height i hi]; unfold hole; dsimp only; rw [neg_sq]
      have hb : (x-center i)^2 ≤ 1 := by
        nlinarith [sq_abs (x-center i),mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1+|x-center i| by positivity)]
      rw [Real.sq_sqrt (sub_nonneg.mpr hb)]; ring
    · have hm : (x,(0:ℝ)) ∈ domain g := by
        constructor
        · have hr := (radius_pos g).le
          have hsq := sq_le_sq.mpr (show |x|≤|radius g| by simpa [abs_of_nonneg hr] using hx)
          unfold outer; dsimp only; nlinarith
        · intro i
          have hh : 1 ≤ |x-center i| := (lt_of_not_ge fun he => h ⟨i,he⟩).le
          have hs := sq_le_sq.mpr (show |(1:ℝ)| ≤ |x-center i| by simpa using hh)
          unfold hole; dsimp only; nlinarith
      have hz := (holes_iff _ x 0).mp hm.2
      simp only [abs_zero] at hz
      rw [le_antisymm hz (env_nonneg g x),neg_zero]
      exact (spine_description _ _).mpr (Or.inl ⟨rfl,hm⟩)
  refine ⟨H,fun i hi => ?_⟩
  have h : 1 ≤ -envelope g x := hi.2
  linarith [env_nonneg g x]

private abbrev Segment (g : ℕ) := ↥(Icc (-(radius g)) (radius g))
private def position (g : ℕ) (p : slitSpine g) : Segment g :=
  ⟨p.val.1,by
    have h := p.property.1.1.1
    unfold outer at h
    apply abs_le.mp
    rw [←abs_of_pos (radius_pos g),←sq_le_sq]
    nlinarith [sq_nonneg p.val.2]⟩

private def track (g : ℕ) (t : unitInterval) (p : slitSpine g) : slitSpine g :=
  ⟨move g t p.val,move_stays g t p⟩
private def backed (g : ℕ) : C(Segment g,slitSpine g) where
  toFun x := ⟨(x.val,-envelope g x.val),lower_mem g (abs_le.mpr x.property)⟩
  continuous_toFun := by apply Continuous.subtype_mk; exact continuous_subtype_val.prodMk ((envelope_continuous g).comp continuous_subtype_val).neg

private def toSegment (g : ℕ) : C(slitSpine g, Segment g) :=
  ⟨fun p => position g (track g 1 p), Continuous.subtype_mk
    ((moveX_cont g).comp (continuous_const.prodMk continuous_id)) _⟩

def slitSegmentEquiv (g : ℕ) : HomotopyEquiv (slitSpine g) (Segment g) where
  toFun := toSegment g
  invFun := backed g
  left_inv := by
    apply Homotopic.symm
    refine ⟨{toFun := fun q => track g q.1 q.2
             continuous_toFun := Continuous.subtype_mk (move_cont g) _
             map_zero_left := ?_
             map_one_left := ?_ }⟩
    · intro p; apply Subtype.ext
      have hh := p.property.1.2
      by_cases hy : p.val.2 ≤ 0
      · simp [track,move,hy,moveX]
      · rw [abs_of_pos (lt_of_not_ge hy)] at hh
        simpa [track,move,hy,moveX] using (congrArg (fun y : ℝ => (p.val.1,y)) hh.symm)
    · intro p; apply Subtype.ext
      have hh := (move_stays g 1 p).1.2
      rw [abs_of_nonpos (move_end g p)] at hh
      exact Prod.ext rfl (by change (move g 1 p.val).2 = -envelope g (move g 1 p.val).1; linarith)
  right_inv := by
    have h (x : Segment g) : position g (track g 1 (backed g x)) = x := by
      apply Subtype.ext; exact moveX_lower g 1 _ (neg_nonpos.mpr (env_nonneg g x.val))
    have he : (toSegment g).comp (backed g) = ContinuousMap.id (Segment g) := ContinuousMap.ext h
    rw [he]

/-- The complement in the solid of the entire closed meridian disks
has the homotopy type of an ordinary compact interval. -/
def complementDisksEquivSegment (g : ℕ) : HomotopyEquiv
    ↥(body g \ (⋃ i : Fin g, range (VerticalDisk.diskMap i))) (Segment g) :=
  (cutFloorEquiv g).trans ((floorSlitSpineEquiv g).trans (slitSegmentEquiv g))

theorem complementDisks_contractible (g : ℕ) :
    ContractibleSpace ↥(body g \ (⋃ i : Fin g, range (VerticalDisk.diskMap i))) :=
  (complementDisksEquivSegment g).contractibleSpace_iff.mpr
    ((convex_Icc _ _).contractibleSpace ⟨0,by constructor <;> linarith [radius_pos g]⟩)

end Cut
end EmbeddedSurfaces.Geometry.Seed
