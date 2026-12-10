import EmbeddedSurfaces.Geometry.SeedCutBallEllipses
import EmbeddedSurfaces.Geometry.SeedHeightBall
import EmbeddedSurfaces.Geometry.SeedTaperedRegion

/-! Straighten each opened floor column to a segment of width D(X), keeping
the horizontal coordinate. All bank intervals then have ordinate one. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.CutBall
def taperMap (g : ℕ) : C(Axis g,ℝ) := ⟨fun x => taper g x,by unfold taper; fun_prop⟩
abbrev Flat (g : ℕ) := ↥(thickening (taperMap g))
private def midpoint (g : ℕ) (X : ℝ) := (topHeight g X-capHeight g X)/2
private def half (g : ℕ) : C(Axis g,ℝ) :=
  ⟨fun x => (topHeight g x+capHeight g x)/2,by have ht := top_cont g; unfold capHeight outerHeight; fun_prop⟩

theorem taper_nonneg {g : ℕ} (x : Axis g) : 0≤taper g x :=
  le_min zero_le_one (sub_nonneg.mpr (abs_le.mpr x.property))
private theorem half_nonneg {g : ℕ} (x : Axis g) : 0≤half g x := by
  change 0≤(topHeight g x+capHeight g x)/2
  rcases (abs_le.mpr x.property).lt_or_eq with h|h
  · linarith [gap_pos h]
  obtain ⟨a,b⟩ := gap_tip h; rw [a,b]; norm_num

private theorem half_zero {g : ℕ} (x : Axis g) : half g x=0 ↔ taperMap g x=0 := by
  change (topHeight g x+capHeight g x)/2=0 ↔ min 1 (radius g-|x.val|)=0
  rcases (abs_le.mpr x.property).lt_or_eq with h|h
  · have a := gap_pos h
    exact iff_of_false (by linarith) (lt_min zero_lt_one (sub_pos.mpr h)).ne'
  obtain ⟨a,b⟩ := gap_tip h; simp [a,b,h]

private def recenter (g : ℕ) : opened g ≃ₜ thickening (half g) where
  toFun p := by
    obtain ⟨h,a,b⟩ := (opened_iff g ..).mp p.property
    refine ⟨(⟨p.val.1,abs_le.mp h⟩,p.val.2-midpoint g p.val.1),?_⟩
    change |p.val.2-midpoint g p.val.1|≤(topHeight g p.val.1+capHeight g p.val.1)/2
    apply abs_le.mpr
    change -((topHeight g p.val.1+capHeight g p.val.1)/2)≤_ ∧ _≤(topHeight g p.val.1+capHeight g p.val.1)/2
    unfold midpoint; constructor <;> linarith
  invFun p := by
    refine ⟨(p.val.1.val,p.val.2+midpoint g p.val.1), (opened_iff g ..).mpr ⟨abs_le.mpr p.val.1.property,?_,?_⟩⟩
    all_goals
      have ⟨a,b⟩ := abs_le.mp (show |p.val.2|≤half g p.val.1 from p.property)
      change -((topHeight g p.val.1+capHeight g p.val.1)/2)≤p.val.2 at a
      change p.val.2≤(topHeight g p.val.1+capHeight g p.val.1)/2 at b
      unfold midpoint; linarith
  left_inv p := Subtype.ext (Prod.ext rfl (sub_add_cancel ..))
  right_inv p := Subtype.ext (Prod.ext rfl (add_sub_cancel_right ..))
  continuous_toFun := by
    apply Continuous.subtype_mk; apply Continuous.prodMk
    · apply Continuous.subtype_mk; fun_prop
    · unfold midpoint capHeight outerHeight; have h := top_cont g; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; unfold midpoint capHeight outerHeight; have h := top_cont g; fun_prop

def flattenFloor (g : ℕ) : opened g ≃ₜ Flat g := (recenter g).trans
  (HeightBall.changeHeight (half g) (taperMap g) half_nonneg taper_nonneg half_zero)

def floorFlat (g : ℕ) : floor g ≃ₜ Flat g := ((capEquiv g).trans (openEquiv g)).trans (flattenFloor g)

private def pointAt {g : ℕ} (x : Axis g) (s : Bank) : opened g :=
  (recenter g).symm ⟨(x,half g x*s.val),by
    change |half g x*s.val|≤half g x
    rw [abs_mul,abs_of_nonneg (half_nonneg x)]; exact mul_le_of_le_one_right (half_nonneg x) (abs_le.mpr s.property)⟩

private theorem flatten_eval {g : ℕ} (x : Axis g) (s : Bank) :
    (flattenFloor g (pointAt x s)).val = (x,taper g x*s.val) := by
  let v := recenter g (pointAt x s)
  have eqn : v.val=(x,half g x*s.val) := congrArg Subtype.val ((recenter g).apply_symm_apply _)
  exact HeightBall.changeHeight_value _ _ half_nonneg taper_nonneg half_zero v x s eqn

theorem flatten_x {g : ℕ} (p : opened g) : (flattenFloor g p).val.1.val=p.val.1 := by
  let v := recenter g p
  let x := v.val.1
  obtain ⟨s,es⟩ : ∃ s : Bank, v.val.2=half g x*s.val := by
    by_cases h : half g x=0
    · have hv := v.property; change |v.val.2|≤half g x at hv; rw [h] at hv
      exact ⟨⟨0,by constructor <;> norm_num⟩,by rw [h,zero_mul]; exact abs_eq_zero.mp (le_antisymm hv (abs_nonneg _))⟩
    have hp := (half_nonneg x).lt_of_ne (Ne.symm h)
    have v' : |v.val.2|≤half g x := v.property
    exact ⟨⟨v.val.2/half g x,abs_le.mp (by rw [abs_div,abs_of_pos hp,div_le_one hp]; exact v')⟩,by field_simp⟩
  have e := HeightBall.changeHeight_value (half g) (taperMap g) half_nonneg taper_nonneg half_zero v x s (Prod.ext rfl es)
  exact congrArg (fun q : Axis g × ℝ => q.1.val) e

theorem flat_bank {g : ℕ} (i : Fin g) (b : Bool) (w : closedDisk) :
    let p := floorFlat g (planarPoint (face i b w))
    p.val.1.val=bankX i b w.val.1 ∧ p.val.2=1 := by
  let f := planarPoint (face i b w)
  let v := (openEquiv g) ((capEquiv g) f)
  let x := (recenter g v).val.1
  have exy := congrArg Prod.fst (face_coordinates i b w)
  change v.val=bankPoint i b w.val.1 at exy
  have ex : x.val=bankX i b w.val.1 := congrArg Prod.fst exy
  have cy : (recenter g v).val.2=half g x*1 := by
    change v.val.2-(topHeight g v.val.1-capHeight g v.val.1)/2=(topHeight g v.val.1+capHeight g v.val.1)/2*1
    rw [exy]; change (3+w.val.1)/2-(topHeight g _-capHeight g _)/2=(topHeight g _+capHeight g _)/2*1
    simp only [bankPoint,exact_top]; ring
  let one : Bank := ⟨1,by constructor <;> norm_num⟩
  have e := HeightBall.changeHeight_value (half g) (taperMap g) half_nonneg taper_nonneg half_zero (recenter g v) x one (Prod.ext rfl cy)
  have tip : taper g x=1 := by
    have hu := VerticalDisk.parameter_bound w.property
    have hw := w.property; change w.val.1^2+w.val.2^2≤1 at hw
    have hi : w.val.1≤1 := by nlinarith [sq_nonneg (w.val.1-1),sq_nonneg w.val.2]
    have dist : |bankX i b w.val.1-center i|=(19+w.val.1)/16 := by cases b <;> simp [bankX,abs_of_nonneg (by linarith : 0≤(19+w.val.1)/16)]
    obtain ⟨a,d⟩ := abs_le.mp (show |bankX i b w.val.1-center i|≤5/4 by rw [dist]; linarith)
    unfold taper; rw [ex]; apply min_eq_left
    have pos := center_pos i; have gap := center_margin i
    have k : |bankX i b w.val.1|≤radius g-1 := abs_le.mpr ⟨by linarith [radius_pos g],by linarith⟩
    linarith
  refine ⟨(congrArg (fun z : Axis g × ℝ => z.1.val) e).trans ex,?_⟩
  exact (congrArg Prod.snd e).trans (by change taper g x*1=1; rw [tip,one_mul])

theorem flat_positive {g : ℕ} (q : Flat g) (hs : |q.val.2|<taper g q.val.1) :
    0<verticalHeight g ((floorFlat g).symm q) := by
  let x := q.val.1
  have hD : 0<taper g x := (abs_nonneg _).trans_lt hs
  have hx : |x.val|<radius g := by
    have k : 0<radius g-|x.val| := hD.trans_le (min_le_right ..); linarith
  let s : Bank := ⟨q.val.2/taper g x,abs_le.mp (by rw [abs_div,abs_of_pos hD,div_le_one hD]; exact hs.le)⟩
  have ss : |s.val|<1 := by change |q.val.2/taper g x|<1; rw [abs_div,abs_of_pos hD,div_lt_one hD]; exact hs
  have eqn : flattenFloor g (pointAt x s)=q := by
    apply Subtype.ext; rw [flatten_eval]
    exact Prod.ext rfl (by change taper g x*(q.val.2/taper g x)=q.val.2; field_simp)
  have halfP : 0<half g x := by change 0<(topHeight g x+capHeight g x)/2; linarith [gap_pos hx]
  have l : -capHeight g x < (pointAt x s).val.2 := by
    change -capHeight g x<half g x*s.val+(topHeight g x-capHeight g x)/2
    have hm := mul_lt_mul_of_pos_left (abs_lt.mp ss).1 halfP
    change -capHeight g x<(topHeight g x+capHeight g x)/2*s.val+(topHeight g x-capHeight g x)/2
    change (topHeight g x+capHeight g x)/2*(-1)<(topHeight g x+capHeight g x)/2*s.val at hm
    linarith
  have u : (pointAt x s).val.2<topHeight g x := by
    have hm := mul_lt_mul_of_pos_left (abs_lt.mp ss).2 halfP
    change (topHeight g x+capHeight g x)/2*s.val<(topHeight g x+capHeight g x)/2*1 at hm
    change (topHeight g x+capHeight g x)/2*s.val+(topHeight g x-capHeight g x)/2<topHeight g x
    linarith
  have hk := norm_lt_of_strict (pointAt x s) hx l u
  rw [←eqn]; apply verticalHeight_pos
  have e : (floorFlat g).symm (flattenFloor g (pointAt x s)) =
      (capEquiv g).symm ((openEquiv g).symm (pointAt x s)) := by
    apply (floorFlat g).injective
    rw [Homeomorph.apply_symm_apply]
    simp [floorFlat]
  rw [e]; simpa [floorDisk] using hk

theorem flatten_strict {g : ℕ} (p : opened g) (lo : -capHeight g p.val.1<p.val.2)
    (hi : p.val.2<topHeight g p.val.1) :
    |(flattenFloor g p).val.2|<taper g (flattenFloor g p).val.1 := by
  let v := recenter g p
  have hv : |v.val.2|<half g v.val.1 := by
    change |p.val.2-(topHeight g p.val.1-capHeight g p.val.1)/2|< (topHeight g p.val.1+capHeight g p.val.1)/2
    apply abs_lt.mpr; constructor <;> linarith
  obtain ⟨e,h⟩ := HeightBall.changeHeight_strict (half g) (taperMap g) half_nonneg taper_nonneg half_zero v hv
  change (flattenFloor g p).val.1=v.val.1 at e
  rw [e]; exact h

theorem old_open_strict {g : ℕ} (q : floor g) (positive : 0<profile g q.val.1.val)
    (off : ∀ i : Fin g, q.val.1.val.1≠center i ∨ q.val.1.val.2<1) :
    let v := openEquiv g (capEquiv g q)
    |v.val.1|<radius g ∧ -capHeight g v.val.1<v.val.2 ∧ v.val.2<topHeight g v.val.1 := by
  rcases q with ⟨⟨⟨⟨x,y⟩,hm⟩,codes⟩,hh⟩
  let z := flattened g x y
  let X := allShift x z codes
  have H := (profile_pos_iff g (x,y)).mp positive
  have ⟨bound,roof⟩ := flat_under_roof H.1
  change |z|<capHeight g x at roof
  have hy : z<2 := (le_abs_self z).trans_lt (roof.trans_le (min_le_left ..))
  have v (i : Fin g) : Stretch.Valid (center i) x z (codes i) := by
    refine ⟨?_,(hh i).2⟩
    rw [show height z=height y from height_flat ..]; exact (hh i).1
  have keep := allShift_near hy.le v
  have hw : capHeight g X=capHeight g x := by
    by_cases a : ∃ i : Fin g, near x i
    · obtain ⟨i,n⟩ := a; exact (cap_flat i ((keep i).mpr n).le).trans (cap_flat i n.le).symm
    push Not at a; change capHeight g (allShift x z codes)=_; rw [allShift_none a]
  change |X|<radius g ∧ -capHeight g X<z ∧ z<topHeight g X
  rw [hw]; refine ⟨?_,(abs_lt.mp roof).1,lt_top.mpr ⟨hw ▸ (abs_lt.mp roof).2,?_⟩⟩
  · by_cases a : ∃ i : Fin g, near x i
    · obtain ⟨i,n⟩ := a; exact near_bound ((keep i).mpr n)
    push Not at a; change |allShift x z codes|<_; rw [allShift_none a]; exact bound
  · intro i; by_cases n : near x i
    · change z<Stretch.notch |allShift x z codes-center i|; rw [allShift_single n]
      apply Stretch.image_notch_strict hy.le (v i) (flat_hole_strict i (H.2 i))
      rcases off i with neq|less
      · exact Or.inl neq
      right; change y<1 at less; by_contra! z1
      have eqn : height y=1 := (height_flat g x y).symm.trans (height_one z1)
      unfold height at eqn; grind
    · exact hy.trans_le (Stretch.notch_far (le_of_not_gt (fun h => n ((keep i).mp h))))

end EmbeddedSurfaces.Geometry.Seed.CutBall
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.flat_bank
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.flat_positive
