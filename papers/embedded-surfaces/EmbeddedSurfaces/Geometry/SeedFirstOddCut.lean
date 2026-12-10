import EmbeddedSurfaces.Geometry.SeedOddDiskTurn
import EmbeddedSurfaces.Geometry.SeedFirstChords

/-! Cutting the odd page along the actual polygonal access β₂. The two
convex sides of its straight lift meet again through the paired last port.
The argument gives paths on the boundary of the original solid. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
namespace EmbeddedSurfaces.Geometry.Seed.FirstOddCut
open ProductMarking PageBoundary HeightBall PageGaps PolygonTransport
attribute [local irreducible] ProductMarking.actual Seed.surface Seed.level
variable (r : ℕ)
local notation "g" => 2*r+1

def offset (z : Plane) := z.1 - ((z.2+1)/2)*(OddAccess.tip r).val.1

theorem offset_line (t : unitInterval) : offset r (OddAccess.segment r t).val=0 := by
  change t.val*(OddAccess.tip r).val.1-((2*t.val-1+1)/2)*(OddAccess.tip r).val.1=0
  ring

private theorem tip_off (t : unitInterval) (i : Fin g) (b : Bool) (u : unitInterval) :
    OddAccess.segment r t ≠ port i b u := by
  intro e
  apply OddAccess.avoids r t i
  refine ⟨u,?_⟩
  cases b
  · exact congrArg (quotient g) e.symm
  · exact (identified i false u).trans (congrArg (quotient g) e.symm)

def yParameter (z : Square) : unitInterval :=
  ⟨(z.val.2+1)/2,by
    have h:=abs_le.mp ((max_le_iff.mp (show max |z.val.1| |z.val.2| ≤1 from mem_closedBall_zero_iff.mp z.property)).2)
    constructor <;> linarith⟩

theorem on_line (z : Square) :
    quotient g z ∈ range (OddAccess.beta r) ↔ offset r z.val=0 := by
  constructor
  · rintro ⟨t,e⟩
    rcases Quotient.exact e with eqn|⟨i,b,u,eqn,_⟩
    · exact eqn ▸ offset_line r t
    · exact (tip_off r t i b u eqn).elim
  · intro h
    refine ⟨yParameter z,congrArg (quotient g) (Subtype.ext (Prod.ext ?_ ?_))⟩
    · exact (sub_eq_zero.mp h).symm
    · change 2*((z.val.2+1)/2)-1=z.val.2; ring

def bank (b : Bool) : Square := port (lastDisk r) b OddAccess.half
private theorem lastGapMid :
    (OddAccess.tip r).val.1 * (16*radius g) =
      ((position (slot (lastDisk r) false):ℝ)+(position (slot (lastDisk r) false+1):ℝ))/2 := by
  let k:=slot (lastDisk r) false
  change ((((position k:ℝ)+1)+(1/2)*((position (k+1):ℝ)-1-((position k:ℝ)+1)))/(16*radius g))*(16*radius g)=_
  rw [div_mul_cancel₀ _ (mul_pos (by norm_num) (radius_pos g)).ne']; dsimp [k]; ring

theorem banks_opposite :
    offset r (bank r false).val < 0 ∧ 0 < offset r (bank r true).val := by
  let k:=slot (lastDisk r) false
  have other : slot (lastDisk r) true=k+1 := by rw [(last_slots r).2]; dsimp [k]; rw [(last_slots r).1]
  have large : (position k:ℝ)+10 ≤ position (k+1) := by exact_mod_cast position_gap (Nat.lt_succ_self k)
  have a:=(port_bounds (lastDisk r) false OddAccess.half).2
  have b:=(port_bounds (lastDisk r) true OddAccess.half).1
  have m:=lastGapMid r
  change (port _ false _).val.1*_ ≤ (position k:ℝ)+1 at a
  rw [other] at b
  change (OddAccess.tip r).val.1*_=((position k:ℝ)+(position (k+1):ℝ))/2 at m
  have pos : 0<16*radius g := mul_pos (by norm_num) (radius_pos g)
  have left := (mul_lt_mul_iff_left₀ pos).mp (show (bank r false).val.1*_<(OddAccess.tip r).val.1*_ by
    change (port _ false _).val.1*_<(OddAccess.tip r).val.1*_; linarith)
  have right := (mul_lt_mul_iff_left₀ pos).mp (show (OddAccess.tip r).val.1*_<(bank r true).val.1*_ by
    change (OddAccess.tip r).val.1*_< (port _ true _).val.1*_; linarith)
  change (bank r false).val.1-((1+1)/2)*(OddAccess.tip r).val.1<0 ∧
    0<(bank r true).val.1-((1+1)/2)*(OddAccess.tip r).val.1
  constructor <;> linarith

private theorem straight (u v : Square) (t : unitInterval) :
    offset r (FirstChords.segment u v t).val=(1-t.val)*offset r u.val+t.val*offset r v.val := by
  change offset r (AffineMap.lineMap u.val v.val t.val)=_
  rw [AffineMap.lineMap_apply_module]
  change (1-t.val)*u.val.1+t.val*v.val.1-(((1-t.val)*u.val.2+t.val*v.val.2+1)/2)*(OddAccess.tip r).val.1=_
  unfold offset; ring

private theorem way {u v : Square} (same :
    (offset r u.val<0 ∧ offset r v.val<0) ∨ (0<offset r u.val ∧ 0<offset r v.val)) :
    JoinedIn (range (OddAccess.beta r))ᶜ (quotient g u) (quotient g v) := by
  refine ⟨(FirstChords.segment u v).map (quotient g).continuous,?_⟩
  intro t h
  have e := (on_line r _).mp h
  rw [straight] at e
  by_cases z : t=1
  · subst t; simp at e; rcases same with h|h <;> linarith [h.2]
  have pos := sub_pos.mpr (lt_of_le_of_ne t.2.2 (fun k => z (Subtype.ext k)))
  rcases same with ⟨h,j⟩|⟨h,j⟩
  · linarith [mul_neg_of_pos_of_neg pos h,mul_nonpos_of_nonneg_of_nonpos t.2.1 j.le]
  · linarith [mul_pos pos h,mul_nonneg t.2.1 j.le]

theorem page_connected : IsPathConnected (range (OddAccess.beta r))ᶜ := by
  have bounds:=banks_opposite r
  have eqn : quotient g (bank r false)=quotient g (bank r true) := identified (lastDisk r) false _
  refine ⟨quotient g (bank r false),fun e => bounds.1.ne ((on_line r _).mp e),?_⟩
  intro y hy
  obtain ⟨z,rfl⟩:=Quotient.mk_surjective y
  have h : offset r z.val≠0 := fun h => hy ((on_line r _).mpr h)
  rcases h.lt_or_gt with l|l
  · exact way r (Or.inl ⟨bounds.1,l⟩)
  · rw [eqn]; exact way r (Or.inr ⟨bounds.2,l⟩)
end EmbeddedSurfaces.Geometry.Seed.FirstOddCut
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstOddCut.page_connected
