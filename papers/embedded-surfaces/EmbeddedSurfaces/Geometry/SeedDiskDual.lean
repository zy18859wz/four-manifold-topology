import EmbeddedSurfaces.Geometry.SeedDiskBicollar
import EmbeddedSurfaces.Topology.DoubleOverlap
import Mathlib.GroupTheory.FreeGroup.Basic

/-! Disk-dual free generators in the fundamental group of the actual bounded solid.
Paths use the traversal-order convention of the marked van Kampen theorem. -/
noncomputable section
open Set Topology OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.DiskDual
open DiskBicollar
variable {g : ℕ}

def cutSet (g : ℕ) : Set (body g) :=
  {p | ∀ i : Fin g, p.val ∉ range (VerticalDisk.diskMap i)}

private def cutEquiv (g : ℕ) : cutSet g ≃ₜ
    ↥(body g \ (⋃ i : Fin g, range (VerticalDisk.diskMap i))) where
  toFun p := ⟨p.val.val,p.val.property,fun h => let ⟨i,hi⟩ := mem_iUnion.mp h; p.property i hi⟩
  invFun p := ⟨⟨p.val,p.property.1⟩,fun i hi => p.property.2 (mem_iUnion.mpr ⟨i,hi⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

instance cut_contractible (g : ℕ) : ContractibleSpace (cutSet g) :=
  (cutEquiv g).contractibleSpace_iff.mpr (Cut.complementDisks_contractible g)

theorem cut_open (g : ℕ) : IsOpen (cutSet g) := by
  have he : cutSet g = ((Subtype.val : body g → Space) ⁻¹' (⋃ i : Fin g, range (VerticalDisk.diskMap i))ᶜ) := by
    ext x; simp [cutSet]
  rw [he]
  have hc : IsClosed (⋃ i : Fin g, range (VerticalDisk.diskMap i)) :=
    isClosed_iUnion_of_finite (fun i => (VerticalDisk.disk_embedding i).isClosed_range)
  exact hc.isOpen_compl.preimage continuous_subtype_val

def halfInterval (i : Fin g) : Bool → Set ℝ
  | true => Ioo (-(width i)) 0
  | false => Ioo 0 (width i)

theorem half_sub (i : Fin g) (b : Bool) : halfInterval i b ⊆ interval i := by
  cases b <;> intro t ht
  · exact ⟨lt_trans (neg_lt_zero.mpr (width_pos i)) ht.1,ht.2⟩
  · exact ⟨ht.1,lt_trans ht.2 (width_pos i)⟩

def overlap (i : Fin g) (b : Bool) := strip i (halfInterval i b)

private theorem overlap_side (i : Fin g) (b : Bool) : overlap i b ⊆ side i :=
  fun _ h => ⟨h.1,half_sub i b h.2⟩

private theorem overlap_cut (i : Fin g) (b : Bool) : overlap i b ⊆ cutSet g := by
  intro p hp j hj
  by_cases h : i = j
  · subst j
    have hx := (mem_disk_iff i (overlap_side i b hp)).mp hj
    have ht := hp.2
    cases b <;> simp [halfInterval,hx] at ht
  · obtain ⟨w,hw⟩ := hj
    have he : (⟨VerticalDisk.diskMap j w,VerticalDisk.in_body j w⟩ : body g) = p := Subtype.ext hw
    exact Set.disjoint_left.mp (side_disjoint h) (overlap_side i b hp) (he ▸ disk_mem j w)

private def origin : closedDisk := ⟨(0,0),by change (0:ℝ)^2 + 0^2 ≤ 1; norm_num⟩

private def shrink (q : unitInterval × closedDisk) : closedDisk :=
  ⟨((1-q.1.val)*q.2.val.1,(1-q.1.val)*q.2.val.2),by
    have hw := q.2.property
    change q.2.val.1^2+q.2.val.2^2 ≤ 1 at hw
    change ((1-q.1.val)*q.2.val.1)^2+((1-q.1.val)*q.2.val.2)^2 ≤ 1
    rw [mul_pow,mul_pow,←mul_add]
    have ht : (1-q.1.val)^2 ≤ 1 := by
      simpa using sq_le_sq' (a:=1-q.1.val) (b:=1) (by linarith [q.1.property.2]) (by linarith [q.1.property.1])
    exact (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans (by simpa using ht)⟩

private def shrinkHomotopy : (ContinuousMap.id closedDisk).Homotopy (ContinuousMap.const closedDisk origin) where
  toFun := shrink
  continuous_toFun := by unfold shrink; apply Continuous.subtype_mk; fun_prop
  map_zero_left p := by apply Subtype.ext; simp [shrink]
  map_one_left p := by apply Subtype.ext; simp [shrink,origin]

private instance disk_contractible : ContractibleSpace closedDisk :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨origin,⟨shrinkHomotopy⟩⟩

instance side_contractible (i : Fin g) : ContractibleSpace (side i) := by
  letI : ContractibleSpace (interval i) := (convex_Ioo ..).contractibleSpace
    ⟨0,neg_lt_zero.mpr (width_pos i),width_pos i⟩
  exact (product i (interval i) Subset.rfl).symm.contractibleSpace

private def halfPoint (i : Fin g) (b : Bool) : halfInterval i b := by
  cases b
  · exact ⟨width i/2,by constructor <;> linarith [width_pos i]⟩
  · exact ⟨-(width i/2),by constructor <;> linarith [width_pos i]⟩

instance overlap_contractible (i : Fin g) (b : Bool) : ContractibleSpace (overlap i b) := by
  letI : ContractibleSpace (halfInterval i b) := by
    cases b
    · exact (convex_Ioo ..).contractibleSpace ⟨_,(halfPoint i false).property⟩
    · exact (convex_Ioo ..).contractibleSpace ⟨_,(halfPoint i true).property⟩
  exact (product i _ (half_sub i b)).symm.contractibleSpace

/-- Both access points are on the axis of the same solid bicollar. The
preferred path returns on its positive side. -/
def cover (g : ℕ) (p : cutSet g) : StarCover (Fin g) Bool (body g) where
  U := cutSet g
  V := side
  E := overlap
  center := p
  sideBasepoint i := product i _ Subset.rfl (⟨0,neg_lt_zero.mpr (width_pos i),width_pos i⟩,origin)
  overlapBasepoint i b := product i _ (half_sub i b) (halfPoint i b,origin)
  overlap_subset_left := overlap_cut
  overlap_subset_right := overlap_side
  common {x i} hu hv := by
    have hn := fun hx => hu i ((mem_disk_iff i hv).2 hx)
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨true,hv.1,hv.2.1,sub_neg.mpr h⟩
    · exact ⟨false,hv.1,sub_pos.mpr h,hv.2.2⟩
  cover x := by
    classical
    by_cases h : x ∈ cutSet g
    · exact Or.inl h
    · change ¬∀ i : Fin g, x.val ∉ range (VerticalDisk.diskMap i) at h
      push_neg at h
      obtain ⟨i,w,hw⟩ := h
      exact Or.inr ⟨i,(Subtype.ext hw : (⟨_,VerticalDisk.in_body i w⟩ : body g) = x) ▸ disk_mem i w⟩
  disjoint_sides := side_disjoint
  disjoint_overlaps i := by
    intro a b h
    apply Set.disjoint_left.mpr
    intro p ha hb
    have A := ha.2
    have B := hb.2
    cases a <;> cases b <;> simp_all [halfInterval] <;> linarith
  openU := cut_open g
  openV i := strip_open i isOpen_Ioo
  openE i b := strip_open i (by cases b <;> exact isOpen_Ioo)
  connU := inferInstance
  connV _ := inferInstance
  connE _ _ := inferInstance
  preferred := false
  leftPath _ _ := .mk (PathConnectedSpace.somePath _ _)
  rightPath _ _ := .mk (PathConnectedSpace.somePath _ _)

def dual (p : cutSet g) (i : Fin g) : Loops (body g) p.val := (cover g p).stableLetter i true

private def marking (i : Fin g) (b : Bool) : FreeGroup (Fin g) := if b then FreeGroup.of i else 1

private theorem compatible (p : cutSet g) : (cover g p).Compatible
    (1 : (cover g p).CenterGroup →* FreeGroup (Fin g)) (fun _ => 1) marking := by
  constructor
  · intro i; rfl
  · intro i j a; simp

def diskWord (p : cutSet g) : Loops (body g) p.val →* FreeGroup (Fin g) :=
  ((cover g p).mapping (compatible p)).choose

theorem word_dual (p : cutSet g) (i : Fin g) : diskWord p (dual p i) = FreeGroup.of i :=
  ((cover g p).mapping (compatible p)).choose_spec.1.2.2 i true

/-- The disk-crossing words are a free basis in the actual solid. The basepoint
can be anywhere off the disks, including on its boundary. -/
def freeBasis (p : cutSet g) : Loops (body g) p.val ≃* FreeGroup (Fin g) := by
  let back := FreeGroup.lift (dual p)
  have left : back.comp (diskWord p) = MonoidHom.id _ := by
    apply (cover g p).unique_lift
    · ext a
      letI : SimplyConnectedSpace (cover g p).U := inferInstanceAs (SimplyConnectedSpace (cutSet g))
      rw [Subsingleton.elim a 1]; simp
    · intro i; ext a
      letI : SimplyConnectedSpace ((cover g p).V i) := inferInstanceAs (SimplyConnectedSpace (side i))
      rw [Subsingleton.elim a 1]; simp
    · intro i b
      cases b
      · change back (diskWord p ((cover g p).stableLetter i (cover g p).preferred)) =
          (cover g p).stableLetter i (cover g p).preferred
        rw [StarCover.stableLetter_preferred]
        exact (congrArg back (diskWord p).map_one).trans back.map_one
      · change back (diskWord p (dual p i)) = dual p i
        simp [back,word_dual]
  have right : (diskWord p).comp back = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    simp [back,word_dual]
  exact { diskWord p with invFun := back, left_inv := DFunLike.congr_fun left,
                          right_inv := DFunLike.congr_fun right }

theorem freeBasis_dual (p : cutSet g) (i : Fin g) : freeBasis p (dual p i) = FreeGroup.of i :=
  word_dual p i

end EmbeddedSurfaces.Geometry.Seed.DiskDual
