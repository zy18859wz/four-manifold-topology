import EmbeddedSurfaces.Geometry.SeedPageCommutators
import EmbeddedSurfaces.Geometry.SeedPageProjection
import EmbeddedSurfaces.Geometry.SeedBoundaryBasis
/-! Lift the cut-open part and both genuine disk-bicollar halves to the
compact cut solid. Negative axial coordinate lands on the false polygon
bank and positive axial coordinate on the true bank. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.DiskBankLift
open ProductMarking CutBall PolygonTransport DiskBicollar
variable {g : ℕ}

def polygon (g : ℕ) : C(model g,HeightBall.Square) :=
  ⟨fun x => (cutMarking g (ball g x)).1, continuous_fst.comp ((cutMarking g).continuous.comp (ball g).continuous)⟩

theorem square_commutes (g : ℕ) (x : model g) :
    quotient g (polygon g x)=PageProjection.project (collapse g x) := by
  have e := congrArg Prod.fst (descend_glue g (cutMarking g) diskParameter cutMarking_disk (ball g x))
  have h : glue g (ball g x)=collapse g x := by
    change collapse g ((ball g).symm (ball g x))=collapse g x; rw [Homeomorph.symm_apply_apply]
  rw [h] at e; exact e.symm

theorem polygon_face (i : Fin g) (b : Bool) (w : closedDisk) :
    polygon g (face i b w)=port i b (diskParameter w).1 := congrArg Prod.fst (cutMarking_disk i b w)

private def restr (g : ℕ) := (DiskDual.cutSet g).restrictPreimage (collapse g)
private theorem splitHomeo (g : ℕ) : IsHomeomorph (restr g) := by
  apply isHomeomorph_iff_isQuotientMap_injective.mpr
  refine ⟨(quotientMap g).restrictPreimage_isOpen (DiskDual.cut_open g),?_⟩
  intro x y h
  exact Subtype.ext (injective_off (congrArg Subtype.val h) x.property)

def cleanLift (g : ℕ) : C(DiskDual.cutSet g,model g) :=
  ⟨fun x => (((splitHomeo g).homeomorph (restr g)).symm x).val,continuous_subtype_val.comp ((splitHomeo g).homeomorph (restr g)).symm.continuous⟩

theorem collapses_clean (g : ℕ) (x : DiskDual.cutSet g) : collapse g (cleanLift g x)=x.val :=
  congrArg Subtype.val (((splitHomeo g).homeomorph (restr g)).apply_symm_apply x)

def coord (i : Fin g) (b : Bool) (s : unitInterval) : interval i := by
  let u:=s.val*width i/2
  have hu : 0≤u := by positivity [s.property.1,width_pos i]
  have hv : u<width i := by unfold u; nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (width_pos i).le,width_pos i]
  exact ⟨if b then u else -u,by cases b <;> change _ < _ ∧ _ < _ <;> constructor <;> dsimp <;> linarith [width_pos i]⟩

def half (i : Fin g) (b : Bool) (w : closedDisk) : C(unitInterval,side i) where
  toFun s := product i (interval i) (fun _ h=>h) (coord i b s,w)
  continuous_toFun := by
    refine (product i (interval i) (fun _ h=>h)).continuous.comp (Continuous.prodMk ?_ continuous_const)
    apply Continuous.subtype_mk; cases b <;> simp only [coord,ite_false,ite_true,Bool.false_eq_true] <;> fun_prop

private def pos (i j : Fin g) (b : Bool) : Bool := if j < i then true else if j = i then b else false
private def bank (y : ℝ) (b : Bool) : Bank :=
  ⟨if b then height y else -height y,by have h:=height_mem y; cases b <;> constructor <;> dsimp <;> linarith [h.1,h.2]⟩

private theorem stations (i : Fin g) (b : Bool) (w : closedDisk) (s : unitInterval) :
    (half i b w s).val.val.1 = center i+(coord i b s).val := rfl

def lift (i : Fin g) (b : Bool) (w : closedDisk) : C(unitInterval,model g) where
  toFun s := ⟨((half i b w s).val,fun j => bank (half i b w s).val.val.2.1 (pos i j b)),by
    intro j
    let y:=(half i b w s).val.val.2.1
    have H:=height_mem y
    have hw:=width_le i
    have hu:=(coord i b s).property
    change -width i < (coord i b s).val ∧ (coord i b s).val < width i at hu
    change |(bank y (pos i j b):ℝ)|=height y ∧ 0≤((half i b w s).val.val.1-center j)*(bank y (pos i j b):ℝ)
    rw [stations]
    rcases lt_trichotomy j i with h|h|h
    · have c:=Cycles.gap h
      simp [bank,pos,h,abs_of_nonneg H.1]; exact mul_nonneg (by linarith [hu.1]) H.1
    · subst j; cases b
      · simp only [pos, lt_irrefl, if_false, if_true]
        change |-height y|=_ ∧ 0≤(center i+(coord i false s).val-center i)*(-height y)
        rw [abs_neg,abs_of_nonneg H.1]
        exact ⟨rfl,mul_nonneg_of_nonpos_of_nonpos (by
          change center i+ -(s.val*width i/2)-center i≤0; nlinarith [mul_nonneg s.property.1 (width_pos i).le]) (neg_nonpos.mpr H.1)⟩
      · simp only [pos, lt_irrefl, if_false, if_true]
        change |height y|=_ ∧ 0≤(center i+(coord i true s).val-center i)*(height y)
        rw [abs_of_nonneg H.1]
        exact ⟨rfl,mul_nonneg (by change 0≤center i+s.val*width i/2-center i; nlinarith [mul_nonneg s.property.1 (width_pos i).le]) H.1⟩
    · have c:=Cycles.gap h
      have sub : center i+(coord i b s).val-center j ≤ 0 := by linarith [hu.2]
      have m := mul_nonneg_of_nonpos_of_nonpos sub (neg_nonpos.mpr H.1)
      simpa [bank,pos,h.not_gt,h.ne',abs_of_nonneg H.1] using m⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk (continuous_subtype_val.comp (half i b w).continuous) (continuous_pi fun j=>?_ )
    apply Continuous.subtype_mk
    cases p : pos i j b <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> unfold height <;> fun_prop

theorem collapse_lift (i : Fin g) (b : Bool) (w : closedDisk) (s : unitInterval) :
    collapse g (lift i b w s)=(half i b w s).val := rfl

theorem half_zero (i : Fin g) (b : Bool) (w : closedDisk) :
    (half i b w 0).val=⟨VerticalDisk.diskMap i w,VerticalDisk.in_body i w⟩ := by
  apply Subtype.ext
  change DiskChart.forward i ((coord i b 0).val,w.val)=_
  have eqn : (coord i b 0).val=0 := by cases b <;> simp [coord]
  rw [eqn,DiskChart.at_zero]; rfl

theorem lift_zero (i : Fin g) (b : Bool) (w : closedDisk) : lift i b w 0=face i b w := by
  have hp:=congrArg Subtype.val (half_zero i b w)
  have h := over_disk w (lift i b w 0) hp
  have hy := (VerticalDisk.range_eq_slice i ▸ (show VerticalDisk.diskMap i w ∈ range (VerticalDisk.diskMap i) from ⟨w,rfl⟩)).2
  have eqn : ((lift i b w 0).val.2 i:ℝ)=if b then 1 else -1 := by
    change (bank (half i b w 0).val.val.2.1 (pos i i b):ℝ)=_
    rw [half_zero]; simp [pos,bank,height_one hy.2]
  rcases h with h|h <;> cases b <;> first | exact h | (rw [h,face_bank] at eqn; norm_num at eqn)

theorem end_overlap (i : Fin g) (b : Bool) (w : closedDisk) : (half i b w 1).val∈DiskDual.overlap i (!b) := by
  refine ⟨(half i b w 1).property.1,?_⟩
  rw [stations]
  cases b <;> change _ < _ ∧ _ < _ <;> unfold coord <;> dsimp <;> constructor <;> linarith [width_pos i]

end EmbeddedSurfaces.Geometry.Seed.DiskBankLift
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskBankLift.lift_zero
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskBankLift.square_commutes
