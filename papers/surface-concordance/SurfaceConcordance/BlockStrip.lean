import SurfaceConcordance.BlockProduct

/-! Cut away from the corners of the glued annulus. The larger strip has
two genuine bicollars in the product coordinates of the double. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Geometric Topology Set
open Klein (Ann V joint torus)
open scoped Manifold ContDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Cut
open Cyclic

def stripTile : C(Ann,Tile) :=
  ⟨fun z => ⟨(alongArc (-1/4) (1/2) z.1,z.2),.inl
    ⟨⟨-1/4+1/2*(z.1:ℝ),by constructor <;> linarith [z.1.property.1,z.1.property.2],rfl⟩,
      mem_univ _⟩⟩,
    (((alongArc _ _).continuous.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩

def strip := doubleTile.L.comp stripTile

theorem strip_inj : Function.Injective strip := by
  intro x y e
  have h := congrArg Subtype.val (doubleTile.inj_left e)
  exact Prod.ext (along_inj (-1/4) (1/2) (by norm_num) (by norm_num) (by norm_num)
    (congrArg Prod.fst h)) (congrArg (fun p : Cycle × Cycle => p.2) h)

def narrow (t : I) : I := ⟨1/4 + t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
def large (t : I) : I := ⟨1/8 + 3*t.val/4,by constructor <;> linarith [t.property.1,t.property.2]⟩
def adjust (t : I) : I := ⟨1/6 + 2*t.val/3,by constructor <;> linarith [t.property.1,t.property.2]⟩
theorem narrow_eq (t : I) (x : Cycle) : strip (narrow t,x) = annular (t,x) := by
  apply congrArg doubleTile.L
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change ang (-1/4+1/2*(1/4+(t:ℝ)/2)) = ang (((t:ℝ)-1/2)/4)
  congr 1
  ring

theorem large_cont : Continuous large :=
  (show Continuous (fun t : I => 1/8 + 3*t.val/4) by fun_prop).subtype_mk _
def big : C(Ann,Surface) := strip.comp
  ⟨fun a => (large a.1,a.2),(large_cont.comp continuous_fst).prodMk continuous_snd⟩
theorem big_inj : Function.Injective big := by
  rintro ⟨t,x⟩ ⟨s,y⟩ h
  have e : (large t,x) = (large s,y) := strip_inj h
  have f : 1/8+3*t.val/4 = 1/8+3*s.val/4 := congrArg (fun z : Ann => z.1.val) e
  exact Prod.ext (Subtype.ext (by linarith)) (show x = y from (Prod.mk.inj e).2)

theorem adjust_eq (t : I) (x : Cycle) : big (adjust t,x) = annular (t,x) := by
  rw [← narrow_eq]
  apply congrArg strip
  refine Prod.ext (Subtype.ext ?_) rfl
  change 1/8+3*(1/6+2*t.val/3)/4 = 1/4+t.val/2
  ring

theorem big_open : interior (range big) = big '' annulusEndsᶜ := by
  obtain ⟨c,_⟩ := surface_closed.2
  exact External.annulus_interior ⟨c⟩ big big_inj

theorem small_inside (a : Ann) : annular a ∈ interior (range big) := by
  rw [big_open]
  refine ⟨(adjust a.1,a.2),?_,adjust_eq _ _⟩
  change ¬ (adjust a.1 = 0 ∨ adjust a.1 = 1)
  rintro (e|e) <;> have h := congrArg Subtype.val e <;> norm_num [adjust] at h <;>
    linarith [a.1.property.1,a.1.property.2]

def outside := (interior (range big))ᶜ
instance outside_compact : CompactSpace ↥outside :=
  isCompact_iff_compactSpace.mp isOpen_interior.isClosed_compl.isCompact

theorem outside_rest {x : Surface} (h : x ∈ outside) : x ∈ restA := by
  intro e
  obtain ⟨a,rfl⟩ := interior_subset e
  exact h (small_inside a)

theorem big_outside (z : Ann) : big z ∈ outside ↔ z ∈ annulusEnds := by
  change big z ∉ interior (range big) ↔ _
  rw [big_open]
  constructor
  · intro h
    by_contra k
    exact h ⟨z,k,rfl⟩
  · rintro h ⟨x,hx,e⟩
    exact hx ((big_inj e).symm ▸ h)

end Cut
end SurfaceConcordance.GraphBuild
