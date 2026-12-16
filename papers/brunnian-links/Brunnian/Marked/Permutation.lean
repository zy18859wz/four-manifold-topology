module

public import Brunnian.Marked.Axis
public import Brunnian.Marked.Comparison
public import Brunnian.Marked.Existence

/-!
# Independence of the fiber balls and permutation of the marked pieces

The ordered disk theorem is used in dimension three only. Product
coordinates, the shell diffeomorphism, the simultaneous matching on all
the seams and the smooth diffeomorphism of the two realizations are
constructed here.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Marked

open Set Function Packing

/-- The relative ordered disk theorem for two systems of positive affine
embeddings of the closed three-ball in its interior. The positive scales
in Chart ensure that the orientation signs agree in each pair. See
Hirsch, *Differential Topology*, chapter 8, §§1 and 3. -/
def OrderedBalls : Prop :=
  ∀ {ι : Type} [Finite ι] (L M : Layout ι),
    ∃ H : Motion true (disk 3) (sphere 2),
      ∀ i, EqOn (H.last ∘ (L.chart i).map) (M.chart i).map (disk 3)

variable {ι κ : Type} [Finite ι] {A : ι → Entry} {B : κ → Entry}
    {L : Layout ι} {M : Layout κ} {X Y : Four}

theorem move_holes (motion : OrderedBalls) (L : Layout ι) (M : Layout κ) (e : ι ≃ κ) :
    ∃ h, IsDiff h handle handle ∧ EqOn h id seam ∧
      ∀ i, EqOn (h ∘ L.holes i) (M.holes (e i)) handle := by
  obtain ⟨H,matchAll⟩ := motion L (M.reindex e)
  have d := H.diff (sphere_disk_subset 2)
  refine ⟨change 2 2 id H.last,?_,?_,?_⟩
  · rw [← prod_handle]
    exact change_diff (n := 3) (j := 3) (by decide) (by decide)
      (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1) (.id _) d
  · intro x hx
    have h : H.last (right 2 x) = right 2 x :=
      congrArg Prod.snd (H.fixed 1 (right_mem_Icc.mpr zero_le_one) _ (prod_seam.ge hx).2)
    rw [change,h,id_eq,unpack,id_eq]
  · intro i x hx
    obtain ⟨l,r⟩ := (L.chart i).coordinates hx
    change pair 2 (left 2 ((L.chart i).tube x)) (H.last (right 2 ((L.chart i).tube x))) =
      pair 2 (left 2 x) ((M.chart (e i)).map (right 2 x))
    rw [l,r]
    exact congrArg (pair 2 (left 2 x)) (matchAll i (prod_handle.ge hx).2)

/-- The marked product for a specified layout always exists. -/
theorem construct (fill : FillingTheorem) (A : ι → Entry) (L : Layout ι) :
    ∃ X, Nonempty (Diagram A L.holes X) := realize fill A L.tubes

/-- Simultaneously permute the slots and change the balls. Each
prescribed diffeomorphism of marked entries is retained pointwise. -/
theorem naturality (b : SupportedBoundaryGerm) (motion : OrderedBalls)
    (d : Diagram A L.holes X) (t : Diagram B M.holes Y) (e : ι ≃ κ)
    {f : ι → V → V} (df : ∀ i, IsDiff (f i) (A i).piece.pts (B (e i)).piece.pts)
    (mark : ∀ i, EqOn ((B (e i)).mark ∘ f i) (A i).mark (bd4 (A i).piece.pts)) :
    ∃ r, IsDiff r X.pts Y.pts ∧ EqOn (r ∘ d.shell) t.shell seam ∧
      ∀ i, EqOn (r ∘ d.put i) (t.put (e i) ∘ f i) (A i).piece.pts := by
  obtain ⟨_,d',fixed,hole⟩ := move_holes motion L M e
  exact d.compare t e b df mark d' fixed hole

/-- The permutation assertion of Section 2 with every marked summand
unchanged, even in the presence of repeated entries. -/
theorem permutation (b : SupportedBoundaryGerm) (motion : OrderedBalls)
    (d : Diagram A L.holes X) (t : Diagram B M.holes Y) (e : ι ≃ κ)
    (same : ∀ i, B (e i) = A i) :
    ∃ r, IsDiff r X.pts Y.pts ∧ EqOn (r ∘ d.shell) t.shell seam ∧
      ∀ i, EqOn (r ∘ d.put i) (t.put (e i)) (A i).piece.pts := by
  exact naturality b motion d t e (f := fun _ => id)
    (fun i => by rw [same]; exact .id _) (fun i => by rw [same]; exact fun _ _ => rfl)

theorem independence (b : SupportedBoundaryGerm) (motion : OrderedBalls) {N : Layout ι}
    (d : Diagram A L.holes X) (t : Diagram A N.holes Y) :
    ∃ r, IsDiff r X.pts Y.pts ∧ EqOn (r ∘ d.shell) t.shell seam ∧
      ∀ i, EqOn (r ∘ d.put i) (t.put i) (A i).piece.pts :=
  permutation b motion d t (Equiv.refl ι) (fun _ => rfl)

end Brunnian.Marked
