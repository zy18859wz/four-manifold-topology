import EmbeddedSurfaces.Geometry.SeedOddAccess
import EmbeddedSurfaces.Geometry.SeedBankBasis
/-! The small odd circle is traversed once in decreasing angular coordinate.
Based by the actual second access it gives the last positive disk generator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.OddBoundaryWord
open ProductMarking PageGaps PagePerimeter PolygonTransport
private abbrev g (r : ℕ) := 2*r+1
private def bankGap (r : ℕ) : C(unitInterval,HeightBall.Square) :=
  gap (g r) (slot (lastDisk r) false) (by rw [(last_slots r).1]; dsimp [g]; omega)
private def lo (s : unitInterval) : unitInterval :=
  ⟨(1-s.val)/2,by linarith [s.property.2],by linarith [s.property.1]⟩
private def hi (s : unitInterval) : unitInterval :=
  ⟨(1+s.val)/2,by linarith [s.property.1],by linarith [s.property.2]⟩

private def access (r : ℕ) : Path (rim (-3)) (bankGap r OddAccess.half) :=
  ⟨OddAccess.segment r,Subtype.ext ((OddAccess.segment_zero r).trans rim_south.symm),OddAccess.segment_one r⟩
private def lower (r : ℕ) : Path (bankGap r OddAccess.half) (bankGap r 0) where
  toFun s := bankGap r (lo s)
  continuous_toFun := (bankGap r).continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  source' := congrArg (bankGap r) (Subtype.ext (by change (1-(0:ℝ))/2=1/2; norm_num))
  target' := congrArg (bankGap r) (Subtype.ext (by change (1-(1:ℝ))/2=0; norm_num))
private def upper (r : ℕ) : Path (bankGap r OddAccess.half) (bankGap r 1) where
  toFun s := bankGap r (hi s)
  continuous_toFun := (bankGap r).continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  source' := congrArg (bankGap r) (Subtype.ext (by change (1+(0:ℝ))/2=1/2; norm_num))
  target' := congrArg (bankGap r) (Subtype.ext (by change (1+(1:ℝ))/2=1; norm_num))
private theorem glue (r : ℕ) : quotient (g r) (bankGap r 0)=quotient (g r) (bankGap r 1) :=
  congrArg Subtype.val (odd_closes r)

def lap (r : ℕ) : Path (OddAccess.q₂ r).val (OddAccess.q₂ r).val :=
  ((lower r).map (quotient _).continuous).trans
    ((((upper r).map (quotient _).continuous).symm).cast (glue r) rfl)

private theorem at_closed (r : ℕ) (s : unitInterval) :
    oddCircle r (s.val : AddCircle (1:ℝ))=oddGap r s := by
  by_cases b : s.val<1
  · exact circleOf_at _ _ s b
  · have e : s=1 := Subtype.ext (le_antisymm s.property.2 (le_of_not_gt b))
    subst s
    have p := circleOf_at _ (odd_closes r) 0 (by norm_num)
    simpa [oddCircle,AddCircle.coe_period] using p.trans (odd_closes r)

theorem lap_angle (r : ℕ) (s : unitInterval) :
    lap r s = (oddCircle r (((1/2-s.val:ℝ)):AddCircle (1:ℝ))).val := by
  rw [lap,Path.trans_apply]
  split_ifs with h
  · let t : unitInterval := ⟨2*s.val,by linarith [s.property.1],by linarith⟩
    change (oddGap r (lo t)).val=_
    rw [←at_closed]
    have eqn : (lo t).val=1/2-s.val := by change (1-2*s.val)/2=_; ring
    rw [eqn]
  · let t : unitInterval := ⟨2*s.val-1,by linarith,by linarith [s.property.2]⟩
    change (oddGap r (hi (unitInterval.symm t))).val=_
    rw [←at_closed]
    have eqn : (hi (unitInterval.symm t)).val=(1/2-s.val)+1 := by
      change (1+(1-(2*s.val-1)))/2=_; ring
    rw [eqn,AddCircle.coe_add_period]

/-- The based loop is the upper-page copy of the specified second
access, the chosen boundary orientation, and the reverse access. -/
def basedLoop (r : ℕ) : Path (root (g r)) (root (g r)) :=
  let a := (access r).map (quotient _).continuous
  a.trans ((lap r).trans a.symm)

theorem access_formula (r : ℕ) (s : unitInterval) :
    (access r).map (quotient (g r)).continuous s = OddAccess.beta r s := rfl

theorem based_word (r : ℕ) :
    toLoop (.mk (basedLoop r))=generator (lastDisk r) := by
  let Q:=quotient (g r)
  let a := (Path.Homotopic.Quotient.mk (access r)).map Q
  let l := (Path.Homotopic.Quotient.mk (lower r)).map Q
  let u := (Path.Homotopic.Quotient.mk (upper r)).map Q
  have basing : a=whisker _ (bankGap r OddAccess.half) := by
    apply congrArg (fun c : Arrow (rim (-3)) _ => c.map Q); exact Subsingleton.elim .. 
  have L : a ▷ l=whisker _ (bankGap r 0) := by rw [basing]; exact PolygonTransport.traverse _ _
  have U : a ▷ u=whisker _ (bankGap r 1) := by rw [basing]; exact PolygonTransport.traverse _ _
  have alg {X : Type} [TopologicalSpace X] {p x y z : X} (a : Arrow p x)
      (l : Arrow x y) (u : Arrow x z) (e : y=z) :
      a ▷ l ▷ (u.symm.cast e rfl) ▷ a.symm =
        (a ▷ l) ▷ ((a ▷ u).cast rfl e).symm := by
    subst z; simp [rev_trans,Path.Homotopic.Quotient.trans_assoc]
  have result : toLoop (.mk (basedLoop r))=bankJump _ (bankGap r 0) (bankGap r 1) (glue r) := by
    apply toPathClass_injective
    change a ▷ (l ▷ (u.symm.cast (glue r) rfl)) ▷ a.symm=_
    rw [Path.Homotopic.Quotient.trans_assoc,alg,L,U]; rfl
  have low : bankGap r 0=port (lastDisk r) false 1 := gap_start _ _ _
  have high : bankGap r 1=port (lastDisk r) true 1 := gap_end _ _ _ _ (by rw [(last_slots r).1,(last_slots r).2])
  have sameJump {X Y x y : HeightBall.Square} (h : X=x) (k : Y=y)
      (e : Q X=Q Y) (f : Q x=Q y) : bankJump _ X Y e=bankJump _ x y f := by subst X; subst Y; rfl
  exact result.trans ((sameJump low high _ _).trans (generator_constant (lastDisk r) false 1 0))

end EmbeddedSurfaces.Geometry.Seed.OddBoundaryWord
#print axioms EmbeddedSurfaces.Geometry.Seed.OddBoundaryWord.based_word
#print axioms EmbeddedSurfaces.Geometry.Seed.OddBoundaryWord.lap_angle
