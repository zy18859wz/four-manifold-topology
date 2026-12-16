module

public import Brunnian.Marked.PartialCut

/-! # Coordinate formulas for replacing a single slot -/

@[expose] public section
noncomputable section
namespace Brunnian.Marked

open Set Function

variable {ι κ : Type} {S : ι → Region} {f : V → V} {R : Region}

theorem sub_disjoint (i : ι) (s : Pairwise fun j k => Disjoint (S j) (S k))
    {Q : κ ⊕ Others i → Region} (l : ∀ j, Q (.inl j) ⊆ S i)
    (r : ∀ j, Q (.inr j) = S j.val)
    (m : Pairwise fun j k => Disjoint (Q (.inl j)) (Q (.inl k))) :
    Pairwise fun j k => Disjoint (Q j) (Q k) := by
  rintro (j|j) (k|k) ne
  · exact m (fun h => ne (by rw [h]))
  · rw [r]
    exact (s k.property.symm).mono_left (l j)
  · rw [r]
    exact (s j.property).mono_right (l k)
  rw [r,r]
  exact s (fun e => ne (congrArg Sum.inr (Subtype.ext e)))

theorem sub_family (hf : InjOn f R) {P : κ → Region} (m : ∀ j, P j ⊆ R)
    (h : Pairwise fun j k => Disjoint (P j) (P k)) :
    Pairwise fun j k => Disjoint (f '' P j) (f '' P k) := by
  intro j k ne
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  exact disjoint_left.mp (h ne) hx (hf (m k hy) (m j hx) e ▸ hy)

def splice (A : ι → Entry) (i : ι) (B : κ → Entry) : κ ⊕ Others i → Entry :=
  Sum.elim B (fun j => A j.val)

namespace Layout

variable (L : Layout ι) (i : ι) (M : Layout κ)

def expand : Layout (κ ⊕ Others i) where
  chart := Sum.elim (fun k => (L.chart i).comp (M.chart k)) (fun j => L.chart j.val)
  disjoint := by
    refine sub_disjoint i L.disjoint ?_ (fun _ => rfl) ?_
    · intro j
      change ((L.chart i).comp (M.chart j)).map '' disk 3 ⊆ _
      rw [Chart.comp_map,image_comp]
      exact image_mono ((M.chart j).inner.trans inside_subset)
    · intro j k ne
      change Disjoint (((L.chart i).comp (M.chart j)).map '' disk 3)
        (((L.chart i).comp (M.chart k)).map '' disk 3)
      rw [Chart.comp_map,Chart.comp_map,image_comp,image_comp]
      exact sub_family (P := fun a => (M.chart a).map '' disk 3) (L.chart i).emb.inj
        (fun a => (M.chart a).inner.trans inside_subset) M.disjoint ne

theorem expand_left (j : κ) :
    EqOn ((L.expand i M).holes (.inl j)) (L.holes i ∘ M.holes j) handle :=
  (L.chart i).comp_tube (M.chart j)

theorem expand_right (j : Others i) :
    (L.expand i M).holes (.inr j) = L.holes j.val := rfl

theorem open_cut : solids (int4 handle) M.holes ⊆ handle :=
  iUnion_subset fun j => (image_mono inside_subset).trans (M.tubes.maps j).image_subset

theorem expand_shell :
    shellSet (L.expand i M).holes = L.rest i \ L.holes i '' solids (int4 handle) M.holes := by
  have e : (⋃ j, (L.expand i M).holes (.inl j) '' int4 handle) =
      L.holes i '' solids (int4 handle) M.holes := by
    rw [solids,image_iUnion]
    refine iUnion_congr fun j => ?_
    rw [← image_comp]
    exact image_congr ((L.expand_left i M j).mono inside_subset)
  rw [shellSet,drill,iUnion_sum,e,union_comm,← Set.sdiff_sdiff]
  rfl

theorem protect : Disjoint (shellSet L.holes) (L.holes i '' solids handle M.holes) := by
  refine disjoint_left.mpr fun x hx h => ?_
  obtain ⟨y,hy,rfl⟩ := h
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  exact (mem_drill.mp hx).2 i ⟨y,(M.tubes.emb j).maps.image_subset hj,rfl⟩

end Layout

namespace Diagram

variable {A : ι → Entry} {B : κ → Entry} {L : Layout ι} {M : Layout κ} {X : Four}
    (d : Diagram A L.holes X) {i : ι} (t : Diagram B M.holes (A i).piece)

def insertCopies : κ ⊕ Others i → V → V :=
  Sum.elim (fun j => d.put i ∘ t.put j) (fun j => d.put j.val)

theorem insert_emb (z) :
    IsEmb (d.insertCopies t z) (splice A i B z).piece.pts (int4 X.pts) := by
  cases z with
  | inl j => exact (d.putEmb i).comp (Partner.emb_region (t.putEmb j))
  | inr j => exact d.putEmb j.val

theorem insert_disjoint :
    Pairwise fun z w => Disjoint (d.insertCopies t z '' (splice A i B z).piece.pts)
      (d.insertCopies t w '' (splice A i B w).piece.pts) := by
  refine sub_disjoint i d.disjoint ?_ (fun _ => rfl) ?_
  · intro j
    change (d.put i ∘ t.put j) '' (B j).piece.pts ⊆ _
    rw [image_comp]
    exact image_mono ((t.putEmb j).maps.image_subset.trans inside_subset)
  · intro j k ne
    change Disjoint ((d.put i ∘ t.put j) '' (B j).piece.pts)
      ((d.put i ∘ t.put k) '' (B k).piece.pts)
    rw [image_comp,image_comp]
    exact sub_family (P := fun a => t.put a '' (B a).piece.pts) (d.putEmb i).inj
      (fun a => (t.putEmb a).maps.image_subset.trans inside_subset) t.disjoint ne

theorem insert_image [Finite κ] :
    d.rest i \ d.put i '' int4 t.filled =
      X.pts \ ⋃ z, d.insertCopies t z '' int4 (splice A i B z).piece.pts := by
  have e : (⋃ j, d.insertCopies t (.inl j) '' int4 (splice A i B (.inl j)).piece.pts) =
      d.put i '' int4 t.filled := by
    rw [t.interior,image_iUnion]
    exact iUnion_congr fun j => image_comp (d.put i) (t.put j) (int4 (B j).piece.pts)
  rw [iUnion_sum,e,union_comm,← Set.sdiff_sdiff]
  rfl

end Diagram
end Brunnian.Marked
