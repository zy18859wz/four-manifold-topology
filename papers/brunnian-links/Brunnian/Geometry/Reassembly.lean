module

public import Brunnian.Geometry.Pasting
public import Brunnian.Units.Paste

/-!
# Reassembling parametrized families

A face-compatible map on the outside, together with full coordinate
changes on the tubes, determines a map on the filled manifolds. In the
smooth case we use relative collar straightening. The topological case
is ordinary closed-set pasting, with the entire outside map retained.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

variable {ι : Type} {H X Y : Region} {u v r : ι → V → V}

def solids (H : Region) (u : ι → V → V) : Region := ⋃ i, u i '' H

namespace Tubes

theorem solids_sub (h : Tubes H X u) : solids H u ⊆ X :=
  iUnion_subset fun i => (h.maps i).image_subset

variable [Finite ι]

theorem compact (h : Tubes H X u) (hc : IsCompact H) : IsCompact (solids H u) :=
  (h.pieces hc).total

theorem manifold (h : Tubes H X u) (hc : IsCompact H) (hm : ManifoldDim 4 H) :
    ManifoldDim 4 (solids H u) :=
  (h.pieces hc).manifold (fun i => (h.emb i).onto_image.manifoldDim hm)

theorem interior (h : Tubes H X u) (hc : IsCompact H) :
    int4 (solids H u) = solids (int4 H) u :=
  (h.pieces hc).interior.trans (iUnion_congr fun i =>
    ((h.emb i).onto_image.image_inside 4).symm)

theorem boundary (h : Tubes H X u) (hc : IsCompact H) :
    bd4 (solids H u) = solids (bd4 H) u :=
  (h.pieces hc).boundary.trans (iUnion_congr fun i =>
    ((h.emb i).onto_image.image_edge 4).symm)

theorem drill_eq (h : Tubes H X u) (hc : IsCompact H) :
    drill H X u = X \ int4 (solids H u) := by
  rw [h.interior hc]
  rfl

theorem cover (h : Tubes H X u) (hc : IsCompact H) :
    solids H u ∪ drill H X u = X := by
  refine Subset.antisymm (union_subset h.solids_sub drill_subset) (fun x hx => ?_)
  rw [h.drill_eq hc]
  by_cases ha : x ∈ solids H u
  · exact Or.inl ha
  exact Or.inr ⟨hx,fun a => ha (inside_subset a)⟩

theorem meet (h : Tubes H X u) (hc : IsCompact H) :
    solids H u ∩ drill H X u = bd4 (solids H u) := by
  rw [h.drill_eq hc]
  exact Set.ext fun _ => ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,h.solids_sub a.1,a.2⟩⟩

theorem face_in_drill (h : Tubes H X u) (hc : IsCompact H) (i : ι) :
    u i '' bd4 H ⊆ drill H X u := by
  intro x hx
  have : x ∈ bd4 (solids H u) := (h.boundary hc).ge (mem_iUnion.mpr ⟨i,hx⟩)
  exact ((h.meet hc).ge this).2

theorem assemble (h : Tubes H X u) (k : Tubes H Y v) (hc : IsCompact H)
    (hr : ∀ i, IsDiff (r i) H H) :
    ∃ g, IsDiff g (solids H u) (solids H v) ∧
      ∀ i, EqOn (g ∘ u i) (v i ∘ r i) H := by
  choose a ha hl _ using fun i => (h.emb i).onto_image.inverse_exists
  obtain ⟨g,hg,he⟩ := (h.pieces hc).glue (k.pieces hc)
    (fun i => (k.emb i).onto_image.comp ((hr i).comp (ha i)))
  exact ⟨g,hg,fun i z hz => (he i ⟨z,hz,rfl⟩).trans (congrArg (v i ∘ r i) (hl i hz))⟩

theorem compatible {g p : V → V} (h : Tubes H X u) (hc : IsCompact H)
    (hg : ∀ i, EqOn (g ∘ u i) (v i ∘ r i) H)
    (hp : ∀ i, EqOn (p ∘ u i) (v i ∘ r i) (bd4 H)) :
    EqOn g p (bd4 (solids H u)) := by
  rw [h.boundary hc]
  intro x hx
  obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
  exact (hg i (edge_subset hz)).trans (hp i hz).symm

theorem top_extend (h : Tubes H X u) (k : Tubes H Y v) (hc : IsCompact H)
    (hr : ∀ i, IsDiff (r i) H H) {p : V → V}
    (hp : TopIso p (drill H X u) (drill H Y v)) (co : IsCompact (drill H X u))
    (face : ∀ i, EqOn (p ∘ u i) (v i ∘ r i) (bd4 H)) :
    ∃ f, TopIso f X Y ∧ EqOn f p (drill H X u) ∧
      ∀ i, EqOn (f ∘ u i) (v i ∘ r i) H := by
  obtain ⟨g,hg,he⟩ := h.assemble k hc hr
  have agree : EqOn g p (solids H u ∩ drill H X u) := by
    rw [h.meet hc]
    exact h.compatible hc he face
  obtain ⟨f,hf,fg,fp⟩ := hg.top.join hp (h.compact hc) co agree
    (by rw [h.meet hc,k.meet hc]; exact hg.image_edge 4) (h.cover hc) (k.cover hc)
  exact ⟨f,hf,fp,fun i z hz => (fg (mem_iUnion.mpr ⟨i,z,hz,rfl⟩)).trans (he i hz)⟩

theorem smooth_extend {A B : Four} (h : Tubes H A.pts u) (k : Tubes H B.pts v)
    (paste : RelativePaste) (ca : A.Closed) (cb : B.Closed) (hc : IsCompact H)
    (hm : ManifoldDim 4 H) (hr : ∀ i, IsDiff (r i) H H) {p : V → V}
    (hp : IsDiff p (drill H A.pts u) (drill H B.pts v))
    (face : ∀ i, EqOn (p ∘ u i) (v i ∘ r i) (bd4 H)) :
    ∃ f, IsDiff f A.pts B.pts ∧ ∀ i, EqOn (f ∘ u i) (v i ∘ r i) H := by
  obtain ⟨g,hg,he⟩ := h.assemble k hc hr
  have ho : IsDiff p (A.pts \ id '' int4 (solids H u)) (B.pts \ g '' int4 (solids H u)) := by
    rw [image_id,show g '' int4 (solids H u) = int4 (solids H v) from hg.image_inside 4,
      ← h.drill_eq hc,← k.drill_eq hc]
    exact hp
  obtain ⟨f,hf,fg⟩ := paste.full ca cb (h.manifold hc hm) (h.compact hc)
    (IsEmb.incl h.solids_sub) (Partner.emb_target hg.toIsEmb k.solids_sub) ho
    (fun _ hx => (h.compatible hc he face hx).symm)
  exact ⟨f,hf,fun i z hz => (fg (mem_iUnion.mpr ⟨i,z,hz,rfl⟩)).trans (he i hz)⟩

end Tubes
end Brunnian
