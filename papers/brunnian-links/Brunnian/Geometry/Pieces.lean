module

public import Brunnian.Geometry.Isotopy

/-!
# Finite disjoint unions of pieces

This file proves the smooth pasting statements on disjoint compact pieces.
Collar straightening, needed when two pieces meet in a common face, is
kept separate.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

theorem ModeledAt.localize {X Y P O : Region} {x : V} (h : ModeledAt X P x)
    (ho : IsOpen O) (hx : x ∈ O) (e : X ∩ O = Y ∩ O) : ModeledAt Y P x := by
  obtain ⟨U,W,hU,hW,hxU,f,hf⟩ := h
  obtain ⟨g,hg,_,_⟩ := hf.inverse_exists
  obtain ⟨V',hv,eq⟩ := continuousOn_iff'.mp hg.smooth.continuousOn O ho
  have he : (P ∩ W) ∩ V' = (P ∩ W) ∩ g ⁻¹' O := by rw [inter_comm,← eq,inter_comm]
  have im : g '' ((P ∩ W) ∩ V') = (X ∩ U) ∩ O := by
    rw [he,image_inter_preimage,hg.image]
  refine ⟨U ∩ O,W ∩ V',hU.inter ho,hW.inter hv,⟨hxU,hx⟩,Diffeomorphic.symm ?_⟩
  have a : (X ∩ U) ∩ O = Y ∩ (U ∩ O) := by
    rw [inter_right_comm,e,inter_right_comm,inter_assoc]
  rw [← a,← inter_assoc]
  exact ⟨g,hg.toIsEmb.on_image inter_subset_left im⟩

variable {ι : Type} {A B : ι → Region}

structure Pieces (A : ι → Region) : Prop where
  compact : ∀ i, IsCompact (A i)
  disjoint : Pairwise (fun i j => Disjoint (A i) (A j))

namespace Pieces

theorem index (h : Pieces A) {i j : ι} {x : V} (hi : x ∈ A i) (hj : x ∈ A j) : i = j :=
  by_contra fun ne => disjoint_left.mp (h.disjoint ne) hi hj

theorem paste (h : Pieces A) (f : ι → V → V) :
    ∃ g, ∀ i, EqOn g (f i) (A i) := by
  classical
  refine ⟨fun x => if a : ∃ i, x ∈ A i then f a.choose x else x,fun i x hx => ?_⟩
  have a : ∃ j, x ∈ A j := ⟨i,hx⟩
  simp only [dite_eq_left a,h.index a.choose_spec hx]

variable [Finite ι]

theorem total (h : Pieces A) : IsCompact (⋃ i, A i) := isCompact_iUnion h.compact

theorem isolate (h : Pieces A) (i : ι) :
    ∃ O : Region, IsOpen O ∧ A i ⊆ O ∧ (⋃ j, A j) ∩ O = A i ∩ O := by
  let C := ⋃ j : {j // j ≠ i}, A j.val
  have hc : IsClosed C := isClosed_iUnion_of_finite (fun j => (h.compact j.val).isClosed)
  refine ⟨Cᶜ,hc.isOpen_compl,?_,?_⟩
  · intro x hx ha
    obtain ⟨j,hj⟩ := mem_iUnion.mp ha
    exact j.property (h.index hj hx)
  · refine Subset.antisymm ?_ (inter_subset_inter (subset_iUnion A i) Subset.rfl)
    rintro x ⟨ha,hx⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp ha
    by_cases he : j = i
    · exact ⟨he ▸ hj,hx⟩
    · exact False.elim (hx (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩))

theorem local_model (h : Pieces A) {P : Region} {i : ι} {x : V} (hx : x ∈ A i) :
    ModeledAt (⋃ j, A j) P x ↔ ModeledAt (A i) P x := by
  obtain ⟨O,hO,hxO,e⟩ := h.isolate i
  exact ⟨fun m => m.localize hO (hxO hx) e,fun m => m.localize hO (hxO hx) e.symm⟩

theorem manifold (h : Pieces A) (ha : ∀ i, ManifoldDim 4 (A i)) :
    ManifoldDim 4 (⋃ i, A i) := by
  refine ⟨by decide,by decide,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact (h.local_model hi).mpr ((ha i).2.2 x hi)

theorem interior (h : Pieces A) : int4 (⋃ i, A i) = ⋃ i, int4 (A i) := by
  ext x
  constructor
  · rintro ⟨hx,m⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hi,(h.local_model hi).mp m⟩
  · intro hx
    obtain ⟨i,hi,m⟩ := mem_iUnion.mp hx
    exact ⟨mem_iUnion.mpr ⟨i,hi⟩,(h.local_model hi).mpr m⟩

theorem boundary (h : Pieces A) : bd4 (⋃ i, A i) = ⋃ i, bd4 (A i) := by
  ext x
  constructor
  · rintro ⟨hx,hm⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hi,fun he => hm ⟨hx,(h.local_model hi).mpr he.2⟩⟩
  · intro hx
    obtain ⟨i,hi,hm⟩ := mem_iUnion.mp hx
    exact ⟨mem_iUnion.mpr ⟨i,hi⟩,fun he => hm ⟨hi,(h.local_model hi).mp he.2⟩⟩

theorem smooth (h : Pieces A) {f : V → V} (hf : ∀ i, SmoothOn f (A i)) :
    SmoothOn f (⋃ i, A i) := by
  apply SmoothOn.of_local
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨O,hO,hxO,e⟩ := h.isolate i
  exact ⟨O,hO,hxO hi,e.symm ▸ (hf i).mono inter_subset_left⟩

theorem glue (h : Pieces A) (k : Pieces B) {f : ι → V → V}
    (hf : ∀ i, IsDiff (f i) (A i) (B i)) :
    ∃ g, IsDiff g (⋃ i, A i) (⋃ i, B i) ∧ ∀ i, EqOn g (f i) (A i) := by
  obtain ⟨g,hg⟩ := h.paste f
  have d (i : ι) := (hf i).congr (hg i)
  choose r hr hl _ using fun i => (d i).inverse_exists
  obtain ⟨s,hs⟩ := k.paste r
  have ma : MapsTo g (⋃ i, A i) (⋃ i, B i) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,(d i).maps hi⟩
  refine ⟨g,⟨⟨ma,h.smooth (fun i => (d i).smooth),s,?_,
    (k.smooth fun i => (hr i).smooth.congr (hs i)).mono ma.image_subset⟩,?_⟩,hg⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (hs i ((d i).maps hi)).trans (hl i hi)
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    obtain ⟨x,hx,rfl⟩ := (d i).onto hi
    exact ⟨x,mem_iUnion.mpr ⟨i,hx⟩,rfl⟩

end Pieces

theorem Tubes.pieces {H X : Region} {u : ι → V → V} (h : Tubes H X u)
    (c : IsCompact H) : Pieces (fun i => u i '' H) :=
  ⟨fun i => c.image_of_continuousOn (h.emb i).smooth.continuousOn,h.disjoint⟩

end Brunnian
