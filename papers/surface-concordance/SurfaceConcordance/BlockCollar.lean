import SurfaceConcordance.BlockPieces

/-! Product collars of the two cuts in the actual double. The collar
parameter increases from the outer product to the twisted piece. -/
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

def offsetR (i : Bool) (t : I) : ℝ :=
  if i then 15/16-t.val/8 else 1/16+t.val/8
def lateral (i : Bool) (t : I) : I := ⟨offsetR i t,by
  unfold offsetR
  split <;> constructor <;> linarith [t.property.1,t.property.2]⟩
theorem lateral_cont (i : Bool) : Continuous (lateral i) := by
  have c : Continuous (offsetR i) := by unfold offsetR; cases i <;> simp <;> fun_prop
  exact c.subtype_mk _
theorem lateral_inj (i : Bool) : Function.Injective (lateral i) := by
  intro t s e
  have h : offsetR i t = offsetR i s := congrArg Subtype.val e
  apply Subtype.ext
  cases i <;> simp [offsetR] at h <;> linarith only [h]

theorem off_small (i : Bool) (t : I) (x : Cycle) : strip (lateral i t,x) ∈ restA := by
  intro h
  obtain ⟨⟨r,y⟩,e⟩ := interior_subset h
  have k : (narrow r,y) = (lateral i t,x) := strip_inj ((narrow_eq r y).trans e)
  have l : 1/4+r.val/2 = offsetR i t := congrArg (fun z : Ann => z.1.val) k
  cases i <;> simp [offsetR] at l <;>
    linarith only [l,r.property.1,r.property.2,t.property.1,t.property.2]

def radial (i : Bool) : C(I × Tor,↥restA) :=
  ⟨fun z => ⟨strip (lateral i z.1,z.2.1),off_small _ _ _⟩,
    (strip.continuous.comp (((lateral_cont i).comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).subtype_mk _⟩
def collar (i : Bool) : C(I × Tor,N) :=
  fiber.comp ⟨fun z => (radial i z,z.2.2),
    (radial i).continuous.prodMk (continuous_snd.comp continuous_snd)⟩

theorem collar_closed (i : Bool) : IsClosedEmbedding (collar i) := by
  apply (collar i).continuous.isClosedEmbedding
  rintro ⟨s,x,y⟩ ⟨t,u,v⟩ e
  have h : (radial i (s,x,y),y) = (radial i (t,u,v),v) := fiber_closed.injective e
  have k : (lateral i s,x) = (lateral i t,u) :=
    strip_inj (congrArg (fun z : ↥restA × Cycle => z.1.val) h)
  exact Prod.ext (lateral_inj i (Prod.mk.inj k).1)
    (Prod.ext (Prod.mk.inj k).2 (Prod.mk.inj h).2)

theorem collar_center (i : Bool) (z : Tor) : collar i (Concat.mid,z) = cut i z := by
  have h : lateral i Concat.mid = large (endpoint i) := by
    apply Subtype.ext
    cases i <;> norm_num [lateral,offsetR,large,endpoint,Concat.mid,Concat.low]
  apply congrArg fiber
  refine Prod.ext (Subtype.ext ?_) rfl
  change strip (lateral i Concat.mid,z.1) = strip (large (endpoint i),z.1)
  rw [h]

theorem collar_before (i : Bool) (t : I) (z : Tor) (h : t.val < 1/2) :
    collar i (t,z) ∉ other := by
  intro e
  obtain ⟨⟨s,x⟩,k⟩ := (in_other (radial i (t,z)) z.2).mp e
  have w : (large s,x) = (lateral i t,z.1) := strip_inj k
  have l : 1/8+3*s.val/4 = offsetR i t := congrArg (fun a : Ann => a.1.val) w
  cases i <;> simp [offsetR] at l <;> linarith only [l,h,s.property.1,s.property.2]

theorem collar_after (i : Bool) (t : I) (z : Tor) (h : 1/2 < t.val) :
    collar i (t,z) ∉ range piece := by
  intro e
  apply (in_piece (radial i (t,z)) z.2).mp e
  rw [big_open]
  let r := (offsetR i t - 1/8)*4/3
  have bd : 0 < r ∧ r < 1 := by
    unfold r offsetR
    split <;> constructor <;> linarith only [h,t.property.2]
  let s : I := ⟨r,bd.1.le,bd.2.le⟩
  have k : large s = lateral i t := by
    apply Subtype.ext
    change 1/8+3*((offsetR i t - 1/8)*4/3)/4 = offsetR i t
    ring
  refine ⟨(s,z.1),?_,?_⟩
  · change ¬(s = 0 ∨ s = 1)
    rintro (a|a)
    · exact bd.1.ne (show r = 0 from congrArg Subtype.val a).symm
    · exact bd.2.ne (show r = 1 from congrArg Subtype.val a)
  · change strip (large s,z.1) = strip (lateral i t,z.1)
    rw [k]

end Cut
end SurfaceConcordance.GraphBuild
