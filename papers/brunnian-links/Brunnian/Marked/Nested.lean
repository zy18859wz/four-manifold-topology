module

public import Brunnian.Marked.Layout

/-! # Nested finite families of affine balls -/

@[expose] public section
noncomputable section
namespace Brunnian.Marked

open Set Function

variable {ι : Type} {κ : ι → Type}

def flatten (B : ∀ i, κ i → Entry) (z : Σ i, κ i) : Entry := B z.1 z.2

/-- Disjointness at both levels gives disjointness of all composite
images. The index types of the inner families may vary. -/
theorem nested_disjoint {f : ι → V → V} {S : ι → Region}
    (h : Pairwise fun i j => Disjoint (f i '' S i) (f j '' S j))
    (a : ∀ i, InjOn (f i) (S i)) {T : ∀ i, κ i → Region}
    (m : ∀ i, ∀ j, T i j ⊆ S i) (k : ∀ i, Pairwise fun j l => Disjoint (T i j) (T i l)) :
    Pairwise fun x y : Σ i, κ i =>
      Disjoint (f x.1 '' T x.1 x.2) (f y.1 '' T y.1 y.2) := by
  rintro ⟨i,j⟩ ⟨l,q⟩ ne
  by_cases e : i = l
  · subst l
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have d : j ≠ q := fun z => ne (by rw [z])
    exact disjoint_left.mp (k i d) hx (a i (m i q hy) (m i j hx) eq ▸ hy)
  exact (h e).mono (image_mono (m i j)) (image_mono (m l q))

theorem group_images (f : ι → V → V) (g : ∀ i, κ i → V → V)
    (T : ∀ i, κ i → Region) :
    (⋃ x : Σ i, κ i, (f x.1 ∘ g x.1 x.2) '' T x.1 x.2) =
      ⋃ i, f i '' (⋃ j, g i j '' T i j) := by
  ext z
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,x,hx,rfl⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,g i j x,mem_iUnion.mpr ⟨j,x,hx,rfl⟩,rfl⟩
  · intro h
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp h
    obtain ⟨j,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨i,j⟩,y,hy,rfl⟩

/-- Remove a smaller set within each of a disjoint family of embeddings. -/
theorem cut_union {f : ι → V → V} {S T : ι → Region}
    (h : Pairwise fun i j => Disjoint (f i '' S i) (f j '' S j))
    (a : ∀ i, InjOn (f i) (S i)) (m : ∀ i, T i ⊆ S i) :
    (⋃ i, f i '' (S i \ T i)) = (⋃ i, f i '' S i) \ (⋃ i, f i '' T i) := by
  ext x
  constructor
  · intro u
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp u
    refine ⟨mem_iUnion.mpr ⟨i,y,hy.1,rfl⟩,?_⟩
    intro v
    obtain ⟨j,hj⟩ := mem_iUnion.mp v
    by_cases e : i = j
    · subst j
      obtain ⟨z,hz,eq⟩ := hj
      exact hy.2 (a i (m i hz) hy.1 eq ▸ hz)
    exact disjoint_left.mp (h e) (mem_image_of_mem _ hy.1) (image_mono (m j) hj)
  · intro u
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp u.1
    exact mem_iUnion.mpr ⟨i,y,⟨hy,fun k => u.2 (mem_iUnion.mpr ⟨i,y,k,rfl⟩)⟩,rfl⟩

namespace Layout

variable (L : Layout ι) (M : ∀ i, Layout (κ i))

def nested : Layout (Σ i, κ i) where
  chart z := (L.chart z.1).comp ((M z.1).chart z.2)
  disjoint := by
    have q := nested_disjoint (κ := κ) (f := fun i => (L.chart i).map)
      (S := fun _ => disk 3) (T := fun i j => ((M i).chart j).map '' disk 3)
      L.disjoint (fun i => (L.chart i).emb.inj)
      (fun i j => ((M i).chart j).inner.trans inside_subset) (fun i => (M i).disjoint)
    intro x y ne
    rw [Chart.comp_map,Chart.comp_map,image_comp,image_comp]
    exact q ne

theorem nested_hole (i : ι) (j : κ i) :
    EqOn ((L.nested M).holes ⟨i,j⟩) (L.holes i ∘ (M i).holes j) handle :=
  (L.chart i).comp_tube ((M i).chart j)

theorem inner_solids {T : Region} (ht : T ⊆ handle) :
    solids T (L.nested M).holes = ⋃ i, L.holes i '' solids T (M i).holes := by
  refine Eq.trans ?_ (group_images L.holes (fun i => (M i).holes) (fun _ _ => T))
  exact iUnion_congr fun z => image_congr ((L.nested_hole M z.1 z.2).mono ht)

theorem omitted : solids (int4 handle) (L.nested M).holes ⊆ solids handle (L.nested M).holes :=
  iUnion_mono fun _ => image_mono inside_subset

theorem reserved : Disjoint (shellSet L.holes) (solids handle (L.nested M).holes) := by
  rw [L.inner_solids M Subset.rfl]
  refine disjoint_left.mpr fun x hx k => ?_
  obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp k
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  exact (mem_drill.mp hx).2 i ⟨y,((M i).tubes.emb j).maps.image_subset hj,rfl⟩

theorem shells :
    (⋃ i, L.holes i '' shellSet (M i).holes) =
      solids handle L.holes \ solids (int4 handle) (L.nested M).holes := by
  rw [L.inner_solids M inside_subset]
  exact cut_union (f := L.holes) (S := fun _ => handle)
    (T := fun i => solids (int4 handle) (M i).holes)
    L.tubes.disjoint (fun i => (L.tubes.emb i).inj)
    (fun i => iUnion_subset fun j =>
      (image_mono inside_subset).trans ((M i).tubes.maps j).image_subset)

end Layout
end Brunnian.Marked
