module

public import Brunnian.Partner.ConnectedCut

/-! # Compact exteriors of disjoint finite systems -/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function Partner

variable {H X : Region} {ι : Type} {u : ι → V → V}

namespace Tubes

theorem drill_subfamily_insert (H X : Region) (u : ι → V → V) (s : Set ι) (i : ι) :
    drill H X (fun j : (insert i s : Set ι) => u j.val) =
      drill H X (fun j : s => u j.val) \ u i '' int4 H := by
  ext x
  simp [mem_drill,and_assoc,and_comm]

theorem connected_subfamily (h : Tubes H X u) (m : ManifoldDim 4 X) (cx : IsConnected X)
    (a : ManifoldDim 4 H) (c : IsCompact H) (b : IsConnected (bd4 H))
    {s : Set ι} (hs : s.Finite) :
    IsConnected (drill H X (fun j : s => u j.val)) := by
  induction s,hs using Set.Finite.induction_on with
  | empty => simpa [drill] using cx
  | @insert i s hi hs ih =>
    rw [drill_subfamily_insert]
    let _ := hs.to_subtype
    have d := (h.emb i).onto_image
    have e : IsConnected (edge 4 (u i '' H)) := by
      rw [← d.image_edge]
      exact b.image _ ((h.emb i).smooth.continuousOn.mono edge_subset)
    have hm := ((h.subfamily s).exterior m a c).1
    have sub : u i '' H ⊆ drill H X (fun j : s => u j.val) := h.omitted hi
    rw [show u i '' int4 H = inside 4 (u i '' H) from d.image_inside 4]
    exact complement_connected hm ih sub ((h.pieces c).compact i).isClosed e

variable [Finite ι]

theorem connected_exterior (h : Tubes H X u) (m : ManifoldDim 4 X) (cx : IsConnected X)
    (a : ManifoldDim 4 H) (c : IsCompact H) (b : IsConnected (bd4 H)) :
    IsConnected (drill H X u) := by
  have e : drill H X (fun j : (univ : Set ι) => u j.val) = drill H X u := by
    ext x
    simp [mem_drill]
  rw [← e]
  exact h.connected_subfamily m cx a c b finite_univ

omit [Finite ι] in
theorem compact_exterior (h : Tubes H X u) (m : ManifoldDim 4 X) (cx : IsCompact X) :
    IsCompact (drill H X u) := by
  choose W hw e using fun i => (Basis.into_region (h.emb i)).open_inside m
  have d : drill H X u = X \ ⋃ i, W i := by
    ext x
    rw [mem_drill]
    constructor
    · rintro ⟨hx,g⟩
      exact ⟨hx,fun k => Exists.elim (mem_iUnion.mp k) fun i hi => g i ((e i).ge ⟨hx,hi⟩)⟩
    · rintro ⟨hx,g⟩
      exact ⟨hx,fun j hj => g (mem_iUnion.mpr ⟨j,((e j).le hj).2⟩)⟩
  rw [d]
  exact cx.inter_right (isOpen_iUnion hw).isClosed_compl

end Tubes

end Brunnian
