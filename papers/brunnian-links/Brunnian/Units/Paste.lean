module

public import Brunnian.Units.Round
public import Brunnian.Geometry.Restriction

/-!
# Relative collar straightening

The classical input is stated for a single embedded compact piece.
A second map on its outside has matching boundary values and disjoint
interior. Straightening collars on the outside gives a smooth embedding
of their union, keeping the first piece fixed. A compact region C disjoint
from the entire first piece can be kept fixed too. A subset D of C can
be absent from the outside throughout.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function

/-- The elementary manifold, boundary and compactness facts for the
Euclidean models. The actual cap and handle maps are proved in Round. -/
structure RoundInputs : Prop where
  sphereModel : ∃ S : Four, S.pts = sphere 4 ∧ S.Closed
  capModel : ManifoldDim 4 cap
  capCompact : IsCompact cap
  capFace : bd4 cap = seam
  ballCompact : IsCompact (disk 4)
  ballFace : bd4 (disk 4) = sphere 3
  threeFace : edge 3 (disk 3) = sphere 2

/-- Two embeddings of the pieces before straightening in a collar.
D records points omitted far from the gluing locus. -/
structure PasteData (X Y A D : Region) (a f g : V → V) : Prop where
  source : IsEmb a A X
  first : IsEmb f A Y
  second : IsEmb g ((X \ a '' int4 A) \ D) Y
  agree : ∀ x ∈ bd4 A, g (a x) = f x
  disjoint : Disjoint (g '' ((X \ a '' int4 A) \ D)) (f '' int4 A)

/-- Relative uniqueness of collars and extension of a collar to a two-sided
collar. The source piece and its image may have any number of components. -/
def RelativePaste : Prop :=
  ∀ {X Y : Four} {A D C : Region} {a f g : V → V}, X.Closed → Y.Closed →
    ManifoldDim 4 A → IsCompact A → PasteData X.pts Y.pts A D a f g →
    IsCompact C → D ⊆ C → Disjoint C (a '' A) →
    ∃ d, IsEmb d (X.pts \ D) Y.pts ∧ EqOn (d ∘ a) f A ∧
      EqOn d g ((C \ D) ∩ X.pts) ∧
      d '' (X.pts \ D) = f '' A ∪ g '' ((X.pts \ a '' int4 A) \ D)

theorem RoundInputs.closed (r : RoundInputs) {S : Four} (h : S.pts = sphere 4) : S.Closed := by
  obtain ⟨T,ht,hc⟩ := r.sphereModel
  exact ⟨by unfold Body.Compact; rw [h, ← ht]; exact hc.1,
    by rw [h, ← ht]; exact hc.2⟩

theorem RoundInputs.belt_compact (r : RoundInputs) : IsCompact belt := by
  have h (i : Fin 10) : IsClosed {x : V | x i = 0} :=
    isClosed_eq (continuous_apply i) continuous_const
  exact r.capCompact.inter_right ((h 0).inter (h 1))

theorem RelativePaste.full (p : RelativePaste) {X Y : Four} (cx : X.Closed) (cy : Y.Closed)
    {A : Region} (ha : ManifoldDim 4 A) (ca : IsCompact A) {a f g : V → V}
    (ea : IsEmb a A X.pts) (ef : IsEmb f A Y.pts)
    (eg : IsDiff g (X.pts \ a '' int4 A) (Y.pts \ f '' int4 A))
    (agree : ∀ x ∈ bd4 A, g (a x) = f x) :
    ∃ d, IsDiff d X.pts Y.pts ∧ EqOn (d ∘ a) f A := by
  have he : IsEmb g ((X.pts \ a '' int4 A) \ ∅) Y.pts := by
    rw [sdiff_empty]
    exact Partner.emb_target eg.toIsEmb sdiff_subset
  have hd : Disjoint (g '' ((X.pts \ a '' int4 A) \ ∅)) (f '' int4 A) := by
    rw [sdiff_empty,eg.image]
    exact disjoint_sdiff_left
  have data : PasteData X.pts Y.pts A ∅ a f g := ⟨ea,ef,he,agree,hd⟩
  obtain ⟨d,ed,fix,_,cover⟩ := p cx cy ha ca data isCompact_empty Subset.rfl (by simp)
  rw [sdiff_empty] at ed
  rw [sdiff_empty,sdiff_empty,eg.image] at cover
  refine ⟨d, ⟨ed, fun y hy => cover.ge ?_⟩, fix⟩
  by_cases h : y ∈ f '' int4 A
  · exact Or.inl (image_mono inside_subset h)
  · exact Or.inr ⟨hy,h⟩

end Brunnian.KnotUnits
