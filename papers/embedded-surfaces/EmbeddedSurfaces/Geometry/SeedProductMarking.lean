import EmbeddedSurfaces.Geometry.SeedCutBallMarked
import Mathlib.Topology.CompactOpen

/-! A disk with explicitly ordered boundary intervals. The intervals of paired
handles alternate, with one additional adjacent pair in odd genus. Matching
the parametrized faces *before gluing* descends to a marked product on the
actual polynomial solid. -/
noncomputable section
open Set Topology Function
namespace EmbeddedSurfaces.Geometry.Seed.ProductMarking
open HeightBall
variable {g : ℕ}

/-- In each full block the order is a+, b+, a−, b−. The final unpaired
handle, when present, uses two consecutive slots. -/
def slot (i : Fin g) (b : Bool) : ℕ :=
  4*(i.val/2) + i.val%2 + (if b then (if 2*(i.val/2)+1 < g then 2 else 1) else 0)

theorem slot_lt (i : Fin g) (b : Bool) : slot i b < 2*g := by
  unfold slot; cases b <;> split_ifs <;> omega

theorem slot_unique {i j : Fin g} {b c : Bool} (h : slot i b = slot j c) : i=j ∧ b=c := by
  have hi := i.isLt; have hj := j.isLt
  have bounds (k : Fin g) (v : Bool) :
      4*(k.val/2) ≤ slot k v ∧ slot k v < 4*(k.val/2)+4 := by
    unfold slot; cases v <;> split_ifs <;> omega
  have hb := bounds i b; have hc := bounds j c
  have block : i.val/2 = j.val/2 := by omega
  unfold slot at h
  cases b <;> cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true,block] at h <;>
    (try split_ifs at h) <;> first | exact ⟨Fin.ext (by omega),rfl⟩ | omega

private def along (b : Bool) (t : unitInterval) : ℝ := if b then 1-t.val else t.val
private theorem along_mem (b : Bool) (t : unitInterval) : along b t ∈ Icc (0:ℝ) 1 := by
  cases b
  · exact t.property
  · exact ⟨sub_nonneg.mpr t.property.2,by change 1-t.val ≤ 1; linarith [t.property.1]⟩

/-- Physical bank centers in sixteenths of the affine x-coordinate. -/
def position (n : ℕ) := 29+48*(n/2)+38*(n%2)

theorem position_gap {n k : ℕ} (h : n<k) : position n + 10 ≤ position k := by
  unfold position; omega

private def abscissa (i : Fin g) (b : Bool) (t : unitInterval) :=
  ((position (slot i b) : ℝ)-1+2*along b t)/(16*radius g)

private theorem abscissa_mem (i : Fin g) (b : Bool) (t : unitInterval) :
    (abscissa i b t,(1:ℝ)) ∈ Metric.closedBall (0:Plane) 1 := by
  have hs := slot_lt i b
  have h₀ : 1 ≤ position (slot i b) := by unfold position; omega
  have h₁ : position (slot i b)+1 ≤ 48*(g+1) := by unfold position; omega
  have hA : (1:ℝ) ≤ position (slot i b) := by exact_mod_cast h₀
  have hB : (position (slot i b) : ℝ)+1 ≤ 48*((g:ℝ)+1) := by exact_mod_cast h₁
  have ht := along_mem b t
  have hp : 0 < 16*radius g := mul_pos (by norm_num) (radius_pos g)
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  refine ⟨?_,by norm_num⟩
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · apply (le_div_iff₀ hp).2; nlinarith [ht.1]
  · apply (div_le_iff₀ hp).2; unfold radius; linarith [ht.2]

def port (i : Fin g) (b : Bool) : C(unitInterval, Square) where
  toFun t := ⟨_,abscissa_mem i b t⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    cases b <;> apply Continuous.prodMk
    all_goals first | exact continuous_const | unfold abscissa along; simp only [ite_true,ite_false,Bool.false_eq_true]; fun_prop

theorem port_unique {i j : Fin g} {b c : Bool} {t u : unitInterval} (e : port i b t = port j c u) :
    i=j ∧ b=c ∧ t=u := by
  have h := congrArg (fun x : Square => x.val.1) e
  change ((position (slot i b) : ℝ)-1+2*along b t)/_ = ((position (slot j c) : ℝ)-1+2*along c u)/_ at h
  have hd : 16*radius g ≠ 0 := (mul_pos (by norm_num : (0:ℝ)<16) (radius_pos g)).ne'
  field_simp [(radius_pos g).ne'] at h
  have hb := along_mem b t; have hc := along_mem c u
  have he : slot i b = slot j c := by
    rcases lt_trichotomy (slot i b) (slot j c) with hlt|eqn|hlt
    · have : (position (slot i b) : ℝ)+10 ≤ position (slot j c) := by exact_mod_cast position_gap hlt
      linarith [hb.2,hc.1]
    · exact eqn
    · have : (position (slot j c) : ℝ)+10 ≤ position (slot i b) := by exact_mod_cast position_gap hlt
      linarith [hb.1,hc.2]
  obtain ⟨rfl,rfl⟩ := slot_unique he
  refine ⟨rfl,rfl,Subtype.ext ?_⟩
  cases b <;> simp only [along,Bool.false_eq_true,ite_false,ite_true] at h <;> linarith

def pairing (g : ℕ) : Setoid Square where
  r x y := x=y ∨ ∃ (i : Fin g) (b : Bool) (t : unitInterval), x=port i b t ∧ y=port i (!b) t
  iseqv := ⟨fun _ => Or.inl rfl,by
    rintro _ _ (e|⟨i,b,t,rfl,rfl⟩)
    · exact Or.inl e.symm
    · exact Or.inr ⟨i,!b,t,rfl,by simp⟩,by
    rintro x y z (rfl|⟨i,b,t,rfl,rfl⟩) hz
    · exact hz
    rcases hz with rfl|⟨j,c,u,h,rfl⟩
    · exact Or.inr ⟨i,b,t,rfl,rfl⟩
    · obtain ⟨rfl,rfl,rfl⟩ := port_unique h
      exact Or.inl (by simp)⟩

abbrev Page (g : ℕ) := Quotient (pairing g)

private def projection (g : ℕ) : C(Square × unitInterval,Page g × unitInterval) :=
  ⟨fun x => (Quotient.mk _ x.1,x.2),(continuous_quotient_mk'.comp continuous_fst).prodMk continuous_snd⟩

/-- The remaining input concerns a marked ball with disjoint disk faces.
The descent constructs the homeomorphism on the quotient and carries every
point of every original compressing disk to the corresponding product disk. -/
def descend (g : ℕ) (e : Cube ≃ₜ Square × unitInterval) (m : closedDisk ≃ₜ unitInterval × unitInterval)
    (faces : ∀ (i : Fin g) (b : Bool) (w : closedDisk), e (CutBall.diskOnBall i b w) =
      (port i b (m w).1,(m w).2)) : body g ≃ₜ Page g × unitInterval := by
  let f := CutBall.glue g
  let a := (projection g).comp (⟨e,e.continuous⟩ : C(Cube,Square × unitInterval))
  have hf := (CutBall.glue_quotient g).surjective
  have ha : Surjective a := by
    rintro ⟨x,t⟩
    obtain ⟨v,rfl⟩ := Quotient.mk_surjective x
    exact ⟨e.symm (v,t),congrArg (projection g) (e.apply_symm_apply (v,t))⟩
  have eqv (x y : Cube) : f x = f y ↔ a x = a y := by
    rw [CutBall.glue_eq_iff]
    constructor
    · rintro (rfl|⟨i,w,b,rfl,rfl⟩)
      · rfl
      · change (projection g) (e _) = (projection g) (e _)
        rw [faces,faces]
        exact Prod.ext (Quotient.sound (Or.inr ⟨i,b,(m w).1,rfl,rfl⟩)) rfl
    · intro h
      have ht : (e x).2 = (e y).2 := congrArg (fun v : Page g × unitInterval => v.2) h
      have hq := Quotient.exact (congrArg (fun v : Page g × unitInterval => v.1) h)
      change (pairing g).r (e x).1 (e y).1 at hq
      rcases hq with he|⟨i,b,t,hx,hy⟩
      · exact Or.inl (e.injective (Prod.ext he ht))
      · let w := m.symm (t,(e x).2)
        have hw : m w = (t,(e x).2) := m.apply_symm_apply _
        exact Or.inr ⟨i,w,b,e.injective (by rw [faces,hw]; exact Prod.ext hx rfl),
          e.injective (by rw [faces,hw]; exact Prod.ext hy ht.symm)⟩
  let F (x : body g) := a (hf x).choose
  have factor (x : Cube) : F (f x) = a x := (eqv _ x).mp (hf (f x)).choose_spec
  have hi : Injective F := fun x y h =>
    (hf x).choose_spec.symm.trans (((eqv _ _).mpr h).trans (hf y).choose_spec)
  have hs : Surjective F := fun x => let ⟨u,hu⟩ := ha x; ⟨f u,(factor u).trans hu⟩
  let E := Equiv.ofBijective F ⟨hi,hs⟩
  refine { E with
    continuous_toFun := (CutBall.glue_quotient g).continuous_iff.mpr (a.continuous.congr (fun x => (factor x).symm))
    continuous_invFun := ?_ }
  apply (isQuotientMap_quotient_mk' (s := pairing g)).continuous_lift_prod_left
  have H : Continuous (fun z : Square × unitInterval => f (e.symm z)) := f.continuous.comp e.symm.continuous
  apply H.congr
  intro x
  apply E.injective
  change F (f (e.symm x)) = E (E.symm _)
  rw [factor,E.apply_symm_apply]
  exact congrArg (projection g) (e.apply_symm_apply x)

theorem descend_glue (g : ℕ) (e : Cube ≃ₜ Square × unitInterval)
    (m : closedDisk ≃ₜ unitInterval × unitInterval)
    (faces : ∀ (i : Fin g) (b : Bool) (w : closedDisk), e (CutBall.diskOnBall i b w) =
      (port i b (m w).1,(m w).2)) (x : Cube) :
    descend g e m faces (CutBall.glue g x) = (Quotient.mk _ (e x).1,(e x).2) := by
  let u := ((CutBall.glue_quotient g).surjective (CutBall.glue g x)).choose
  change (projection g) (e u) = (projection g) (e x)
  have eqn := ((CutBall.glue_quotient g).surjective (CutBall.glue g x)).choose_spec
  rcases (CutBall.glue_eq_iff u x).mp eqn with he|⟨i,w,b,hu,hx⟩
  · rw [he]
  · rw [hu,hx,faces,faces]
    exact Prod.ext (Quotient.sound (Or.inr ⟨i,b,(m w).1,rfl,rfl⟩)) rfl

end EmbeddedSurfaces.Geometry.Seed.ProductMarking
