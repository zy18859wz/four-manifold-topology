import EmbeddedSurfaces.Geometry.SeedCut
import EmbeddedSurfaces.Geometry.SeedBoundary

/-! Compact separation of the two banks of every polynomial meridian disk.
The extra coordinates record signs in the upper half of the planar floor.
Their values coincide below the holes, including the lower points with the
same transverse x-coordinate as a disk. -/
noncomputable section
open Set Topology Function ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed.CutBall

abbrev Bank := ↥(Icc (-1 : ℝ) 1)
def height (y : ℝ) := min 1 (max 0 y)
theorem height_mem (y : ℝ) : height y ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩
theorem height_one {y : ℝ} (h : 1 ≤ y) : height y = 1 :=
  min_eq_left (h.trans (le_max_right ..))
theorem height_zero {y : ℝ} (h : y ≤ 0) : height y = 0 := by simp [height,h]

def model (g : ℕ) : Set (body g × (Fin g → Bank)) := {p | ∀ j : Fin g,
  |(p.2 j : ℝ)| = height p.1.val.2.1 ∧ 0 ≤ (p.1.val.1 - center j) * (p.2 j : ℝ)}

theorem model_closed (g : ℕ) : IsClosed (model g) := by
  have h : model g = ⋂ j : Fin g, {p : body g × (Fin g → Bank) |
      |(p.2 j : ℝ)| = height p.1.val.2.1} ∩
      {p : body g × (Fin g → Bank) | 0 ≤ (p.1.val.1-center j)*(p.2 j : ℝ)} := by
    ext; simp [model]
  rw [h]
  apply isClosed_iInter; intro j
  apply IsClosed.inter
  · apply isClosed_eq <;> (try unfold height) <;> fun_prop
  · apply isClosed_le continuous_const; fun_prop

instance (g : ℕ) : CompactSpace (model g) := by
  let : CompactSpace (body g) := isCompact_iff_compactSpace.mp (body_compact g)
  exact isCompact_iff_compactSpace.mp (model_closed g).isCompact

/-- Regluing forgets the signs and retains the actual point of the polynomial solid. -/
def collapse (g : ℕ) : C(model g,body g) :=
  ⟨fun p => p.val.1,continuous_fst.comp continuous_subtype_val⟩

private def entry (x y c : ℝ) (b : Bool) : Bank := by
  let u := height y
  let t := if x < c then -u else if c < x then u else if b then u else -u
  have hu := height_mem y
  exact ⟨t, by dsimp [t,u]; split <;> (try split) <;> (try split) <;> constructor <;> linarith [hu.1,hu.2]⟩

private theorem valid (x y c : ℝ) (b : Bool) :
    |(entry x y c b : ℝ)| = height y ∧ 0 ≤ (x-c)*(entry x y c b : ℝ) := by
  have hu := (height_mem y).1
  by_cases hl : x < c
  · simp only [entry,ite_eq_left hl,abs_neg,abs_of_nonneg hu,true_and]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl.le) (neg_nonpos.mpr hu)
  by_cases hr : c < x
  · simp only [entry,ite_eq_right hl,ite_eq_left hr,abs_of_nonneg hu,true_and]
    exact mul_nonneg (sub_nonneg.mpr hr.le) hu
  have he := le_antisymm (le_of_not_gt hr) (le_of_not_gt hl)
  subst c; cases b <;> simp [entry,abs_of_nonneg hu]

private def pointOver {g : ℕ} (p : body g) (b : Bool) : model g :=
  ⟨(p,fun j => entry p.val.1 p.val.2.1 (center j) b),fun j => valid ..⟩

theorem collapse_surjective (g : ℕ) : Surjective (collapse g) := fun p => ⟨pointOver p false,rfl⟩

theorem quotientMap (g : ℕ) : IsQuotientMap (collapse g) :=
  (collapse g).continuous.isClosedMap.isQuotientMap (collapse g).continuous (collapse_surjective g)

variable {g : ℕ}
private theorem center_ne {i j : Fin g} (h : i ≠ j) : center i ≠ center j := by
  rcases lt_or_gt_of_ne h with h|h <;> linarith [Cycles.gap h]

/-- At a zero of the transverse coordinate the polynomial inequality forces
the point either into the disk slit or onto the lower side of the hole. -/
private theorem lower_or_disk (p : body g) (i : Fin g) (he : p.val.1=center i) :
    p.val.2.1 ≤ -1 ∨ 1 ≤ p.val.2.1 := by
  have hb := p.property
  change p.val.2.2^2 - profile g (xy p.val) ≤ 0 at hb
  have hh := ((profile_nonneg_iff _ _).mp (sq_nonneg p.val.2.2 |>.trans (sub_nonpos.mp hb))).2 i
  change 0 ≤ (p.val.1-center i)^2+p.val.2.1^2-1 at hh
  rw [he,sub_self,zero_pow (by decide : 2≠0),zero_add] at hh
  by_cases h : p.val.2.1 ≤ -1
  · exact Or.inl h
  · exact Or.inr (by by_contra! hn; nlinarith [mul_pos (show 0 < p.val.2.1 + 1 by linarith) (show 0 < 1 - p.val.2.1 by linarith)])

private theorem unique_value {x y c u v : ℝ}
    (a : |u| = height y ∧ 0 ≤ (x-c)*u) (b : |v| = height y ∧ 0 ≤ (x-c)*v)
    (h : x≠c ∨ height y = 0) : u=v := by
  rcases h with h|h
  · rcases lt_or_gt_of_ne h with hl|hr
    · have hu := nonpos_of_mul_nonneg_right a.2 (sub_neg.mpr hl)
      have hv := nonpos_of_mul_nonneg_right b.2 (sub_neg.mpr hl)
      exact neg_injective ((abs_of_nonpos hu).symm.trans (a.1.trans (b.1.symm.trans (abs_of_nonpos hv))))
    · have hu := nonneg_of_mul_nonneg_right a.2 (sub_pos.mpr hr)
      have hv := nonneg_of_mul_nonneg_right b.2 (sub_pos.mpr hr)
      exact (abs_of_nonneg hu).symm.trans (a.1.trans (b.1.symm.trans (abs_of_nonneg hv)))
  · exact (abs_eq_zero.mp (a.1.trans h)).trans (abs_eq_zero.mp (b.1.trans h)).symm

private theorem same_code {p q : model g} (h : collapse g p = collapse g q) (j : Fin g)
    (hcut : (collapse g p).val ∉ range (VerticalDisk.diskMap j)) : p.val.2 j = q.val.2 j := by
  have e := q.property j
  change |(q.val.2 j:ℝ)| = height (collapse g q).val.2.1 ∧
    0 ≤ ((collapse g q).val.1-center j)*(q.val.2 j:ℝ) at e
  rw [← h] at e
  apply Subtype.ext; apply unique_value (p.property j) e
  by_cases hx : (collapse g p).val.1=center j
  · have hu : ¬ 1 ≤ (collapse g p).val.2.1 := fun hy =>
      hcut (VerticalDisk.range_eq_slice j ▸ ⟨(collapse g p).property,hx,hy⟩)
    exact Or.inr (height_zero (((lower_or_disk _ j hx).resolve_right hu).trans (by norm_num)))
  · exact Or.inl hx

/-- All fibers away from the geometric closed disks consist of one point. -/
theorem injective_off {p q : model g} (h : collapse g p = collapse g q)
    (outside : ∀ j : Fin g, (collapse g p).val ∉ range (VerticalDisk.diskMap j)) : p=q :=
  Subtype.ext (Prod.ext h (funext fun j => same_code h j (outside j)))

private def sign (i : Fin g) (b : Bool) (j : Fin g) := entry (center i) 1 (center j) b

private theorem bank_value (i : Fin g) (b : Bool) : (sign i b i : ℝ) = if b then 1 else -1 := by
  cases b <;> norm_num [sign,entry,height]

/-- A whole marked face, with exactly the original disk parametrization. -/
def face (i : Fin g) (b : Bool) : C(closedDisk,model g) := by
  let f : C(closedDisk,body g) := ⟨fun w => ⟨VerticalDisk.diskMap i w,VerticalDisk.in_body i w⟩,
    (VerticalDisk.disk_embedding i).continuous.subtype_mk _⟩
  refine ⟨fun w => ⟨(f w, sign i b),?_⟩, ?_⟩
  · intro j
    have hh := (VerticalDisk.range_eq_slice i ▸ (show VerticalDisk.diskMap i w ∈ range (VerticalDisk.diskMap i) from ⟨w,rfl⟩)).2
    change |(sign i b j:ℝ)| = height (VerticalDisk.diskMap i w).2.1 ∧
      0 ≤ ((VerticalDisk.diskMap i w).1-center j)*(sign i b j:ℝ)
    rw [hh.1,height_one hh.2]
    simpa [sign,height_one (show (1:ℝ)≤1 from le_rfl)] using valid (center i) 1 (center j) b
  · exact (f.continuous.prodMk continuous_const).subtype_mk _

@[simp] theorem collapse_face (i : Fin g) (b : Bool) (w : closedDisk) :
    (collapse g (face i b w)).val = VerticalDisk.diskMap i w := rfl

theorem face_bank (i : Fin g) (b : Bool) (w : closedDisk) :
    ((face i b w).val.2 i:ℝ)=if b then 1 else -1 := bank_value i b

theorem face_closedEmbedding (i : Fin g) (b : Bool) : IsClosedEmbedding (face i b) :=
  (face i b).continuous.isClosedEmbedding (fun x y e => (VerticalDisk.disk_embedding i).injective
    (congrArg (fun q : model g => (collapse g q).val) e))

theorem disjoint_faces {i j : Fin g} {b c : Bool} (hne : (i,b) ≠ (j,c)) :
    Disjoint (range (face i b)) (range (face j c)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨w,rfl⟩ ⟨v,he⟩
  by_cases hij : i=j
  · subst j
    have h := congrArg (fun q : model g => (q.val.2 i:ℝ)) he
    change (sign i c i:ℝ) = sign i b i at h
    rw [bank_value,bank_value] at h
    cases c <;> cases b <;> norm_num at *
  · exact Set.disjoint_left.mp (VerticalDisk.disjoint_disks i hij)
      (show (collapse g (face i b w)).val ∈ range (VerticalDisk.diskMap i) from ⟨w,rfl⟩)
      ⟨v,congrArg (fun q : model g => (collapse g q).val) he⟩

theorem over_disk {i : Fin g} (w : closedDisk) (q : model g)
    (hq : (collapse g q).val = VerticalDisk.diskMap i w) :
    q = face i false w ∨ q = face i true w := by
  have hb : (collapse g q).val ∈ range (VerticalDisk.diskMap i) := ⟨w,hq.symm⟩
  have hi := (VerticalDisk.range_eq_slice i ▸ hb).2
  have hh := (q.property i).1
  change |(q.val.2 i:ℝ)| = height (collapse g q).val.2.1 at hh
  rw [height_one hi.2] at hh
  have select (b : Bool) (e : (q.val.2 i:ℝ) = if b then 1 else -1) : q = face i b w := by
    have hp : collapse g q = collapse g (face i b w) := Subtype.ext hq
    apply Subtype.ext; apply Prod.ext hp; funext j
    by_cases h : j=i
    · subst j; exact Subtype.ext (e.trans (bank_value i b).symm)
    · apply same_code hp j
      exact Set.disjoint_left.mp (VerticalDisk.disjoint_disks i (Ne.symm h)) hb
  rcases le_or_gt 0 (q.val.2 i:ℝ) with he|he
  · exact Or.inr (select true (by simpa [abs_of_nonneg he] using hh))
  · exact Or.inl (select false (by rw [abs_of_neg he] at hh; simpa using (neg_eq_iff_eq_neg.mp hh)))

/-- The full equivalence relation of regluing. Only the corresponding
points of opposite labelled disk faces are identified. -/
theorem collapse_eq_iff (p q : model g) : collapse g p = collapse g q ↔ p=q ∨
    ∃ (i : Fin g) (w : closedDisk) (b : Bool), p=face i b w ∧ q=face i (!b) w := by
  constructor
  · intro h
    by_cases outside : ∀ j : Fin g, (collapse g p).val ∉ range (VerticalDisk.diskMap j)
    · exact Or.inl (injective_off h outside)
    · push_neg at outside
      obtain ⟨i,w,hw⟩ := outside
      have hp := over_disk w p hw.symm
      have hq := over_disk w q (congrArg Subtype.val h.symm |>.trans hw.symm)
      rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨i,w,false,rfl,rfl⟩
      · exact Or.inr ⟨i,w,true,rfl,rfl⟩
      · exact Or.inl rfl
  · rintro (rfl|⟨i,w,b,rfl,rfl⟩) <;> rfl

end EmbeddedSurfaces.Geometry.Seed.CutBall

#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.model_closed
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.quotientMap
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.face_closedEmbedding
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.disjoint_faces
#print axioms EmbeddedSurfaces.Geometry.Seed.CutBall.collapse_eq_iff
