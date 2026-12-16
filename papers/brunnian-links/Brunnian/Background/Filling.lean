module

public import Brunnian.Partner.Change
public import Brunnian.Partner.FiniteCut

/-!
# One smooth replacement

We assume smooth gluing along a diffeomorphism of the entire boundaries
of two compact pieces. The ambient manifold may be noncompact. No
statement about surgeries, handles, connectivity of an outside, or
fundamental groups is needed in this input.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

/-- Replace a compact connected codimension-zero piece by another such
piece in the interior of a connected smooth manifold. The outside need
not be connected. The output is realized in the same ambient Euclidean
model, and the comparison is a diffeomorphism of the closed outsides. -/
def SmoothReplacement : Prop :=
  ∀ {A X T : Four} (a : Emb A X), A.Compact → T.Compact →
    MapsTo a.f A.pts (int4 X.pts) → ∀ μ, IsDiff μ (bd4 A.pts) (bd4 T.pts) →
    ∃ (Y : Four) (b : Emb T Y) (r : V → V), Replacement a b μ r

namespace Replacement

variable {A X T Y : Four} {a : Emb A X} {b : Emb T Y} {μ r : V → V}

theorem cover (h : Replacement a b μ r) :
    r '' (X.pts \ a.f '' int4 A.pts) ∪ b.f '' T.pts = Y.pts := by
  rw [h.outside.image]
  exact Subset.antisymm (union_subset sdiff_subset b.emb.maps.image_subset)
    (fun x hx => by
      by_cases s : x ∈ b.f '' int4 T.pts
      · exact Or.inr (image_mono inside_subset s)
      · exact Or.inl ⟨hx,s⟩)

theorem compact (h : Replacement a b μ r) (ha : MapsTo a.f A.pts (int4 X.pts))
    (cx : X.Compact) (ct : T.Compact) : Y.Compact := by
  have t : Tubes A.pts X.pts (fun _ : Unit => a.f) :=
    ⟨fun _ => a.emb.restrict Subset.rfl ha,fun _ _ ne => (ne rfl).elim⟩
  have c := t.compact_exterior X.manifold cx
  rw [drill_single] at c
  rw [Body.Compact,← h.cover]
  exact (c.image_of_continuousOn h.outside.smooth.continuousOn).union
    (ct.image_of_continuousOn b.emb.smooth.continuousOn)

theorem closed (h : Replacement a b μ r) (ha : MapsTo a.f A.pts (int4 X.pts))
    (cx : X.Closed) (ct : T.Compact) : Y.Closed := by
  refine ⟨h.compact ha cx.1 ct,?_⟩
  rw [show edge 4 Y.pts = _ from h.outer.symm,show bd4 X.pts = ∅ from cx.2,image_empty]

/-- The intersection of the two pieces retains the exact boundary parameters. -/
theorem overlap (h : Replacement a b μ r)
    {x y : V} (hx : x ∈ X.pts \ a.f '' int4 A.pts) (hy : y ∈ T.pts) :
    r x = b.f y ↔ ∃ z ∈ bd4 A.pts, a.f z = x ∧ μ z = y := by
  constructor
  · intro e
    have d : y ∈ bd4 T.pts := ⟨hy,fun k => (h.outside.maps hx).2 ⟨y,k,e.symm⟩⟩
    obtain ⟨z,hz,rfl⟩ := h.marking.onto d
    exact ⟨z,hz,h.outside.inj (Partner.image_bd_subset a ⟨z,hz,rfl⟩) hx
      ((h.onSeam z hz).trans e.symm),rfl⟩
  · rintro ⟨z,hz,rfl,rfl⟩
    exact h.onSeam z hz

end Replacement

theorem standard_filling (f : SmoothReplacement) : FillingTheorem := by
  intro A X T a ca cx ct ha μ h
  obtain ⟨Y,b,r,p⟩ := f a ca ct ha μ h
  exact ⟨Y,b,r,p.compact ha cx ct,p⟩

end Brunnian
