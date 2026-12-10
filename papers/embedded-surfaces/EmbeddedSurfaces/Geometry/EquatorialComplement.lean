import EmbeddedSurfaces.Topology.DoubleOverlap
import EmbeddedSurfaces.Topology.RimIncidence
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-! The complement of the equatorial zero set of a continuous function.
The upper and lower open pieces have a product description. Their
overlap is a variable open interval over the complement of the zero set. -/
noncomputable section
namespace EmbeddedSurfaces.Equatorial
open Set OAI.AlgebraicTopology.VanKampen
variable {B : Type*} [TopologicalSpace B] (f : C(B,ℝ))

def Exterior := {p : B × ℝ // f p.1 ≠ 0 ∨ p.2 ≠ 0}
instance : TopologicalSpace (Exterior f) := inferInstanceAs (TopologicalSpace (Subtype _))

abbrev foot (p : Exterior f) := p.val.1
abbrev height (p : Exterior f) := p.val.2

def upper : Set (Exterior f) := {p | -|f (foot f p)| < height f p}
def lower : Set (Exterior f) := {p | height f p < |f (foot f p)|}
def overlap : Set (Exterior f) := upper f ∩ lower f

theorem open_upper : IsOpen (upper f) := isOpen_lt (by fun_prop) (by fun_prop)
theorem open_lower : IsOpen (lower f) := isOpen_lt (by fun_prop) (by fun_prop)
theorem halves_cover : upper f ∪ lower f = univ := by
  apply eq_univ_iff_forall.mpr
  rintro ⟨⟨x,t⟩,ht⟩
  change -|f x| < t ∨ t < |f x|
  by_contra! h
  have hx : |f x| = 0 := by linarith [abs_nonneg (f x)]
  exact ht.elim (fun a => a (abs_eq_zero.mp hx)) (fun a => a (by linarith))

private def above (x : B) (r : Ioi (0:ℝ)) : Exterior f :=
  ⟨(x,r.val - |f x|), by
    by_cases h : f x = 0
    · exact Or.inr (by simpa [h] using r.property.ne')
    · exact Or.inl h⟩

def upperEquiv : upper f ≃ₜ B × Ioi (0:ℝ) where
  toFun p := (foot f p.val,⟨height f p.val + |f (foot f p.val)|, by change 0 < height f p.val + |f (foot f p.val)|; have hp : -|f (foot f p.val)| < height f p.val := p.property; linarith⟩)
  invFun p := ⟨above f p.1 p.2, by change -|f p.1| < p.2.val - |f p.1|; have hp : 0 < p.2.val := p.2.property; linarith⟩
  left_inv p := by apply Subtype.ext; apply Subtype.ext; exact Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv p := Prod.ext rfl (Subtype.ext (sub_add_cancel _ _))
  continuous_toFun := by fun_prop
  continuous_invFun := by unfold above; fun_prop

private def reflect : Exterior f ≃ₜ Exterior f where
  toFun p := ⟨(foot f p,-height f p),p.property.imp_right neg_ne_zero.mpr⟩
  invFun p := ⟨(foot f p,-height f p),p.property.imp_right neg_ne_zero.mpr⟩
  left_inv p := Subtype.ext (Prod.ext rfl (neg_neg _))
  right_inv p := Subtype.ext (Prod.ext rfl (neg_neg _))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def lowerEquiv : lower f ≃ₜ B × Ioi (0:ℝ) :=
  ((reflect f).subtype (p := fun x => x ∈ lower f) (q := fun x => x ∈ upper f)
    (fun p => (neg_lt_neg_iff (a := |f (foot f p)|) (b := height f p)).symm)).trans (upperEquiv f)

private theorem of_between (x : Exterior f) (hx : x ∈ overlap f) : f (foot f x) ≠ 0 := by
  intro h
  obtain ⟨a,b⟩ := hx
  change -|f (foot f x)| < height f x at a
  change height f x < |f (foot f x)| at b
  rw [h,abs_zero] at a b
  linarith

def region (j : Bool) : Set B := if j then {x | 0 < f x} else {x | f x < 0}
def piece (j : Bool) : Set (Exterior f) := overlap f ∩ foot f ⁻¹' region f j

theorem open_region (j : Bool) : IsOpen (region f j) := by
  cases j <;> apply isOpen_lt <;> fun_prop

theorem region_ne (j : Bool) {x : B} (hx : x ∈ region f j) : f x ≠ 0 := by
  cases j
  · exact (show f x < 0 from hx).ne
  · exact (show 0 < f x from hx).ne'

abbrev UnitInterval := Ioo (-1:ℝ) 1

def pieceEquiv (j : Bool) : piece f j ≃ₜ region f j × UnitInterval where
  toFun p := (⟨foot f p.val,p.property.2⟩,⟨height f p.val / |f (foot f p.val)|, by
    have hp := abs_pos.mpr (of_between f p.val p.property.1)
    exact ⟨(lt_div_iff₀ hp).mpr (by simpa [upper] using p.property.1.1),
      (div_lt_iff₀ hp).mpr (by simpa [lower] using p.property.1.2)⟩⟩)
  invFun p := ⟨⟨(p.1.val,p.2.val * |f p.1.val|),Or.inl (region_ne f j p.1.property)⟩, by
    have hp := abs_pos.mpr (region_ne f j p.1.property)
    exact ⟨⟨by change -|f p.1.val| < p.2.val * |f p.1.val|; simpa using mul_lt_mul_of_pos_right p.2.property.1 hp,
      by change p.2.val * |f p.1.val| < |f p.1.val|; simpa using mul_lt_mul_of_pos_right p.2.property.2 hp⟩,p.1.property⟩⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext rfl
    (div_mul_cancel₀ _ (abs_ne_zero.mpr (of_between f p.val p.property.1)))))
  right_inv p := Prod.ext rfl (Subtype.ext
    (mul_div_cancel_right₀ _ (abs_ne_zero.mpr (region_ne f j p.1.property))))
  continuous_toFun := by
    apply Continuous.prodMk
    · fun_prop
    · apply Continuous.subtype_mk; exact Continuous.div (f := fun x : piece f j => height f x.val) (g := fun x => |f (foot f x.val)|) (by fun_prop) (by fun_prop)
        (fun x => abs_ne_zero.mpr (of_between f x.val x.property.1))
  continuous_invFun := by fun_prop


instance halfContractible : ContractibleSpace (Ioi (0:ℝ)) :=
  (convex_Ioi (0:ℝ)).contractibleSpace ⟨1,by norm_num⟩
instance intervalContractible : ContractibleSpace UnitInterval :=
  (convex_Ioo (-1:ℝ) 1).contractibleSpace ⟨0,by constructor <;> norm_num⟩
instance [ContractibleSpace B] : ContractibleSpace (upper f) := (upperEquiv f).contractibleSpace
instance [ContractibleSpace B] : ContractibleSpace (lower f) := (lowerEquiv f).contractibleSpace

/-- Positive vertical parallel of an arbitrary subset of the equator. -/
def push {S : Type*} [TopologicalSpace S] (a : C(S,B)) (r : Ioi (0:ℝ)) : C(S,Exterior f) :=
  ⟨fun x => ⟨(a x,r.val),Or.inr r.property.ne'⟩,by fun_prop⟩

/-- The initial section maps every based loop to the identity, on both
horizontal subsurfaces as well as on the whole unknotted surface. -/
theorem push_trivial [ContractibleSpace B] {S : Type*} [TopologicalSpace S]
    (a : C(S,B)) (r : Ioi (0:ℝ)) (p : S) (g : Loops S p) :
    RimIncidence.onLoops (push f a r) p g = 1 := by
  let up : C(S,upper f) := ⟨fun x => ⟨push f a r x, show -|f (a x)| < r.val from lt_of_le_of_lt (neg_nonpos.mpr (abs_nonneg _)) r.property⟩,
    (push f a r).continuous.subtype_mk _⟩
  change RimIncidence.onLoops ((into (upper f)).comp up) p g = 1
  rw [RimIncidence.onLoops_comp,Subsingleton.elim (RimIncidence.onLoops up p g) 1,map_one]

private def mid (j : Bool) (p : region f j) : piece f j :=
  (pieceEquiv f j).symm (p,⟨0,by constructor <;> norm_num⟩)

/-- Two genuine half-space pieces in the open complement. Arbitrary paths
in a given half give the same path classes since that half is contractible. -/
def cover [ContractibleSpace B] (hp : ∀ j, IsPathConnected (region f j))
    (a : upper f) (b : lower f) (v : ∀ j, region f j) : StarCover Unit Bool (Exterior f) where
  U := upper f
  V _ := lower f
  E _ := piece f
  center := a
  sideBasepoint _ := b
  overlapBasepoint _ j := mid f j (v j)
  overlap_subset_left _ _ := fun _ hx => hx.1.1
  overlap_subset_right _ _ := fun _ hx => hx.1.2
  common {x} _ hu hl := by
    rcases lt_or_gt_of_ne (of_between f x ⟨hu,hl⟩) with h | h
    · exact ⟨false,⟨hu,hl⟩,h⟩
    · exact ⟨true,⟨hu,hl⟩,h⟩
  cover x := ((show x ∈ upper f ∪ lower f from halves_cover f ▸ mem_univ x)).imp_right fun h => ⟨(),h⟩
  disjoint_sides := fun _ _ h => False.elim (h (Subsingleton.elim _ _))
  disjoint_overlaps _ := by
    intro i j h
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx := hx.2; have hy := hy.2
    cases i <;> cases j <;> simp_all [region] <;> linarith
  openU := open_upper f
  openV _ := open_lower f
  openE _ j := ((open_upper f).inter (open_lower f)).inter ((open_region f j).preimage (by fun_prop))
  connU := inferInstance
  connV _ := inferInstance
  connE _ j := by
    letI := (isPathConnected_iff_pathConnectedSpace.mp (hp j))
    exact (pieceEquiv f j).symm.pathConnectedSpace
  preferred := false
  leftPath _ _ := .mk (PathConnectedSpace.somePath _ _)
  rightPath _ _ := .mk (PathConnectedSpace.somePath _ _)

variable [ContractibleSpace B] (hp : ∀ j, IsPathConnected (region f j))
  (a : upper f) (b : lower f) (v : ∀ j, region f j)

def groupEquiv : Loops (Exterior f) a.val ≃* Multiplicative ℤ := by
  let P := cover f hp a b v
  letI : SimplyConnectedSpace P.U := inferInstanceAs (SimplyConnectedSpace (upper f))
  letI : SimplyConnectedSpace (P.V ()) := inferInstanceAs (SimplyConnectedSpace (lower f))
  exact DoubleOverlap.equivalence P

theorem groupEquiv_crossing : groupEquiv f hp a b v ((cover f hp a b v).stableLetter () true) =
    Multiplicative.ofAdd 1 := by
  let P := cover f hp a b v
  letI : SimplyConnectedSpace P.U := inferInstanceAs (SimplyConnectedSpace (upper f))
  letI : SimplyConnectedSpace (P.V ()) := inferInstanceAs (SimplyConnectedSpace (lower f))
  exact DoubleOverlap.winding_generator P

end EmbeddedSurfaces.Equatorial
