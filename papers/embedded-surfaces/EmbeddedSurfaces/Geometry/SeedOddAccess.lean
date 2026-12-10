import EmbeddedSurfaces.Geometry.SeedPageGaps
import EmbeddedSurfaces.Geometry.SeedPageWall
import EmbeddedSurfaces.Geometry.SeedPageProjection
/-! The second odd-genus access is an embedded arc in the actual page. It
avoids every disk arc and meets the vertical perimeter only at its ends. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.OddAccess
open ProductMarking HeightBall PageGaps
def half : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
private def k (r : ℕ) := slot (lastDisk r) false
private theorem bound (r : ℕ) : k r+1<2*(2*r+1) := by unfold k; rw [(last_slots r).1]; omega
def q₂ (r : ℕ) : Side (2*r+1) := oddGap r half

def tip (r : ℕ) : Square := gap (2*r+1) (k r) (bound r) half
private theorem tip_x (r : ℕ) : |(tip r).val.1|≤1 :=
  (max_le_iff.mp (mem_closedBall_zero_iff.mp (tip r).property)).1

def segment (r : ℕ) : C(unitInterval,Square) where
  toFun t := ⟨(t.val*(tip r).val.1,2*t.val-1),by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    refine ⟨?_,abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩⟩
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg t.property.1]
    simpa using mul_le_mul t.property.2 (tip_x r) (abs_nonneg _) zero_le_one⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop

theorem segment_zero (r : ℕ) : ((segment r) 0).val=(0,-1) := by
  change ((0:ℝ)*_,2*0-1)=_; simp
theorem segment_one (r : ℕ) : segment r 1 = tip r := by
  apply Subtype.ext; change ((1:ℝ)*_,2*1-1)=((tip r).val.1,1); norm_num

private theorem off (r : ℕ) (t : unitInterval) (i : Fin (2*r+1)) (b : Bool) (v : unitInterval) :
    segment r t ≠ port i b v := by
  by_cases h : t=1
  · subst t; rw [segment_one]
    exact gap_off (k r) (bound r) half (by norm_num [half]) i b v
  intro e
  have y := congrArg (fun q : Square => q.val.2) e
  change 2*t.val - 1=1 at y
  exact h (Subtype.ext (by change t.val=1; linarith))

def beta (r : ℕ) : Path (PageBoundary.south (2*r+1)) (q₂ r).val where
  toFun t := Quotient.mk _ (segment r t)
  continuous_toFun := continuous_quotient_mk'.comp (segment r).continuous
  source' := congrArg (Quotient.mk _) (Subtype.ext (segment_zero r))
  target' := congrArg (Quotient.mk _) (segment_one r)

theorem avoids (r : ℕ) (t : unitInterval) (i : Fin (2*r+1)) : beta r t ∉ range (PageProjection.arc i) := by
  rintro ⟨v,e⟩
  have h := Quotient.exact e.symm
  change (pairing _).r (segment r t) (port i false v) at h
  rcases h with h|⟨j,b,s,h,_⟩
  · exact off r t i false v h
  · exact off r t j b s h

theorem injective (r : ℕ) : Injective (beta r) := by
  intro t u e
  have h := Quotient.exact e
  change (pairing _).r (segment r t) (segment r u) at h
  rcases h with h|⟨i,b,s,h,_⟩
  · have y := congrArg (fun q : Square => q.val.2) h
    change 2*t.val-1=2*u.val-1 at y; exact Subtype.ext (by linarith)
  · exact False.elim (off r t i b s h)

theorem interior_avoids (r : ℕ) (t : unitInterval) (h : 0<t.val ∧ t.val<1) :
    beta r t ∉ PageBoundary.perimeter (2*r+1) := by
  rintro ⟨q,e,n,_⟩
  have H := Quotient.exact e.symm
  change (pairing _).r (segment r t) q at H
  rcases H with rfl|⟨i,b,v,H,_⟩
  · have small : ‖(segment r t).val‖<1 := by
      change max |t.val*(tip r).val.1| |2*t.val-1| < 1
      rw [max_lt_iff,abs_mul,abs_of_nonneg t.property.1]
      exact ⟨lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left (tip_x r) t.property.1) h.2,
        abs_lt.mpr ⟨by linarith [h.1],by linarith [h.2]⟩⟩
    exact small.ne n
  · exact off r t i b v H

theorem through_odd (r : ℕ) : oddCircle r ((1/2:ℝ) : AddCircle (1:ℝ))=q₂ r :=
  circleOf_at _ (odd_closes r) half (by norm_num [half])

private def horizontal (g : ℕ) (t : unitInterval) (h : t=0 ∨ t=1) : C(Page g,surface g) where
  toFun q := ⟨((actual g).symm (q,t)).val,PageBoundary.endpoint g q t h⟩
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
    ((actual g).symm.continuous.comp (continuous_id.prodMk continuous_const))) _

def down (r : ℕ) : Path (horizontal _ 1 (Or.inr rfl) (q₂ r).val)
    (horizontal _ 0 (Or.inl rfl) (q₂ r).val) where
  toFun u := vertical (q₂ r,unitInterval.symm u)
  continuous_toFun := vertical.continuous.comp (continuous_const.prodMk unitInterval.continuous_symm)
  source' := by simp; rfl
  target' := by simp; rfl

/-- The upper copy of β₂, the descending fiber, and the lower β₂ reversed,
as a path in the original polynomial boundary. -/
def lambda₂ (r : ℕ) : Path
    (horizontal _ 1 (Or.inr rfl) (PageBoundary.south (2*r+1)))
    (horizontal _ 0 (Or.inl rfl) (PageBoundary.south (2*r+1))) :=
  ((beta r).map (horizontal _ 1 (Or.inr rfl)).continuous).trans
    ((down r).trans ((beta r).map (horizontal _ 0 (Or.inl rfl)).continuous).symm)

end EmbeddedSurfaces.Geometry.Seed.OddAccess
#print axioms EmbeddedSurfaces.Geometry.Seed.OddAccess.avoids
#print axioms EmbeddedSurfaces.Geometry.Seed.OddAccess.injective
#print axioms EmbeddedSurfaces.Geometry.Seed.OddAccess.interior_avoids
#print axioms EmbeddedSurfaces.Geometry.Seed.OddAccess.lambda₂
