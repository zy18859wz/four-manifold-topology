import EmbeddedSurfaces.Geometry.SeedFirstOddCut
import EmbeddedSurfaces.Geometry.SeedEvenSimpleCircuit

/-! In the square before gluing, the even first page arc cuts out precisely
two affine line segments. Port identifications account for their common tip. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
namespace EmbeddedSurfaces.Geometry.Seed.FirstEvenLines
open ProductMarking HeightBall FirstChords FirstOddCut PolygonTransport
variable {g : ℕ}

def arm (a : unitInterval) (i : Fin g) (b : Bool) (y : ℝ) :=
  (1-(y+1)/2)*a.val+((y+1)/2)*(port i b half).val.1
def diff (a : unitInterval) (i : Fin g) (b : Bool) (z : Plane) := z.1-arm a i b z.2

theorem segval (a : unitInterval) (i : Fin g) (b : Bool) (t : unitInterval) :
    (segment (southAt a) (port i b half) t).val=((1-t.val)*a.val+t.val*(port i b half).val.1,2*t.val-1) := by
  change AffineMap.lineMap (southAt a).val (port i b half).val t.val=_
  rw [AffineMap.lineMap_apply_module]
  exact Prod.ext rfl (by change (1-t.val)*(-1)+t.val*1=2*t.val-1; ring)

theorem on_arm (a : unitInterval) (i : Fin g) (b : Bool) (z : Square) :
    z ∈ range (segment (southAt a) (port i b half)) ↔ diff a i b z.val=0 := by
  constructor
  · rintro ⟨t,rfl⟩; rw [segval]; unfold diff arm; dsimp; ring
  · intro h
    have e := sub_eq_zero.mp h
    exact ⟨yParameter z,Subtype.ext ((segval _ _ _ _).trans (Prod.ext e.symm (by change 2*((z.val.2+1)/2)-1=z.val.2; ring)))⟩

theorem arc_images (a b : unitInterval) (i : Fin g) (v : Bool) :
    range (arc a b i v) = range (leg a i v) ∪ range (leg b i (!v)) := by
  rw [arc,Path.trans_range,Path.symm_range]; rfl

private theorem lift_arm (a : unitInterval) (i : Fin g) (b : Bool) (z : Square)
    (h : quotient g z∈range (leg a i b)) :
    z∈range (segment (southAt a) (port i b half)) ∨ z=port i (!b) half := by
  obtain ⟨t,ht⟩:=h
  rcases Quotient.exact ht with e|⟨j,c,u,e,eqn⟩
  · exact Or.inl ⟨t,e⟩
  · have k:=congrArg (fun w : Square => w.val.2) e
    change (segment (southAt a) (port i b half) t).val.2=1 at k
    rw [segval] at k
    have one : t=1 := Subtype.ext (by dsimp only at k; change t.val=1; linarith)
    subst t
    change segment (southAt a) (port i b half) 1=port j c u at e
    rw [Path.target] at e
    obtain ⟨rfl,rfl,rfl⟩:=port_unique e
    exact Or.inr eqn

theorem arc_lifts (a b : unitInterval) (i : Fin g) (v : Bool) (z : Square) :
    quotient g z∈range (arc a b i v) ↔ diff a i v z.val=0 ∨ diff b i (!v) z.val=0 := by
  rw [arc_images,mem_union,←on_arm,←on_arm]
  constructor
  · rintro (h|h)
    · rcases lift_arm a i v z h with hh|k
      · exact Or.inl hh
      · exact Or.inr ⟨1,(segment _ _).target.trans k.symm⟩
    · rcases lift_arm b i (!v) z h with hh|k
      · exact Or.inr hh
      · simp only [Bool.not_not] at k; exact Or.inl ⟨1,(segment _ _).target.trans k.symm⟩
  · rintro (⟨t,e⟩|⟨t,e⟩)
    · exact Or.inl ⟨t,congrArg (quotient g) e⟩
    · exact Or.inr ⟨t,congrArg (quotient g) e⟩

theorem ordered {a b : unitInterval} (hab : a<b) (i : Fin g) (z : Square) :
    arm a i false z.val.2 < arm b i true z.val.2 := by
  let t:=yParameter z
  change (1-t.val)*a.val+t.val*(port i false half).val.1<
    (1-t.val)*b.val+t.val*(port i true half).val.1
  by_cases ht : t=1
  · rw [ht]; simpa using FirstChords.port_order i
  · exact add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (show a.val<b.val from hab) (sub_pos.mpr (lt_of_le_of_ne t.property.2 (fun e => ht (Subtype.ext e)))))
      (mul_le_mul_of_nonneg_left (FirstChords.port_order i).le t.property.1)

theorem affine (a : unitInterval) (i : Fin g) (b : Bool) (u v : Square) (t : unitInterval) :
    diff a i b (segment u v t).val=(1-t.val)*diff a i b u.val+t.val*diff a i b v.val := by
  change diff a i b (AffineMap.lineMap u.val v.val t.val)=_
  rw [AffineMap.lineMap_apply_module]
  unfold diff arm
  change (1-t.val)*u.val.1+t.val*v.val.1-((1-(((1-t.val)*u.val.2+t.val*v.val.2)+1)/2)*a.val+
    (((1-t.val)*u.val.2+t.val*v.val.2)+1)/2*(port i b half).val.1)=_
  ring

end EmbeddedSurfaces.Geometry.Seed.FirstEvenLines
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstEvenLines.arc_lifts
#print axioms EmbeddedSurfaces.Geometry.Seed.FirstEvenLines.ordered
