module

public import Brunnian.Partner.Cut
public import Brunnian.Partner.Supported

/-!
# A separating compact face

A decomposition keeps track of both sides of the cutting face. The
ambient manifold need not be compact and may have other boundary
components. Exchanging the two sides will allow either embedding to be
kept fixed in the subsequent smoothing construction.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Partner

open Set Function Filter Topology Branched

structure Decomposition (X A B S : Region) : Prop where
  ambient : ManifoldDim 4 X
  left : ManifoldDim 4 A
  right : ManifoldDim 4 B
  compact : IsCompact S
  interior : S ⊆ int4 X
  cover : A ∪ B = X
  meet : A ∩ B = S
  faceL : bd4 A ∩ int4 X = S
  faceR : bd4 B ∩ int4 X = S
  closedL : ∀ x ∈ X \ A, ∀ᶠ y in 𝓝 x, y ∈ X → y ∉ A
  closedR : ∀ x ∈ X \ B, ∀ᶠ y in 𝓝 x, y ∈ X → y ∉ B

namespace Decomposition

variable {X A B S Y A' B' S' C D : Region} {f g : V → V} {x : V}

theorem swap (s : Decomposition X A B S) : Decomposition X B A S :=
  ⟨s.ambient,s.right,s.left,s.compact,s.interior,(union_comm _ _).trans s.cover,
    (inter_comm _ _).trans s.meet,s.faceR,s.faceL,s.closedR,s.closedL⟩

theorem split (mx : ManifoldDim 4 X) (ma : ManifoldDim 4 A) (ca : IsCompact A)
    (ax : A ⊆ int4 X) : Decomposition X A (X \ int4 A) (bd4 A) := by
  have sub := ax.trans inside_subset
  have eq : bd4 (X \ int4 A) = bd4 X ∪ bd4 A := complement_edge mx ma ca.isClosed ax
  refine ⟨mx,ma,(complement mx ma ca.isClosed ax).1,closed_face ma ca,edge_subset.trans ax,
    ?_,?_,inter_eq_self_of_subset_left (edge_subset.trans ax),?_,?_,?_⟩
  · exact Subset.antisymm (union_subset sub sdiff_subset) (fun x hx => by
      by_cases h : x ∈ int4 A
      · exact Or.inl h.1
      · exact Or.inr ⟨hx,h⟩)
  · exact Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩
  · rw [eq]
    exact Set.ext fun _ => ⟨fun h => h.1.elim (fun e => (e.2 h.2).elim) id,
      fun h => ⟨Or.inr h,ax h.1⟩⟩
  · intro y hy
    filter_upwards [ca.isClosed.isOpen_compl.mem_nhds hy.2] with z hz using fun _ => hz
  · intro y hy
    have hi : y ∈ int4 A := by_contra fun h => hy.2 ⟨hy.1,h⟩
    obtain ⟨U,hu,hyU,_,j⟩ := local_inside sub mx hi
    filter_upwards [hu.mem_nhds hyU] with z hz using fun h k => k.2 (j ⟨h,hz⟩)

theorem of_emb (mx : ManifoldDim 4 X) (ma : ManifoldDim 4 A) (ca : IsCompact A)
    (a : IsEmb f A (int4 X)) :
    Decomposition X (f '' A) (X \ f '' int4 A) (f '' bd4 A) := by
  have h := a.onto_image
  rw [show f '' int4 A = int4 (f '' A) from h.image_inside 4,
    show f '' bd4 A = bd4 (f '' A) from h.image_edge 4]
  exact split mx (h.manifoldDim ma) (ca.image_of_continuousOn a.smooth.continuousOn)
    a.maps.image_subset

theorem subL (s : Decomposition X A B S) : A ⊆ X := subset_union_left.trans s.cover.le
theorem subR (s : Decomposition X A B S) : B ⊆ X := s.swap.subL
theorem inL (s : Decomposition X A B S) : S ⊆ A := s.meet.ge.trans inter_subset_left
theorem inR (s : Decomposition X A B S) : S ⊆ B := s.swap.inL
theorem onR (s : Decomposition X A B S) : S ⊆ bd4 B := s.faceR.ge.trans inter_subset_left

theorem right_iff (s : Decomposition X A B S) (hx : x ∈ X) :
    x ∈ B ↔ x ∉ A ∨ x ∈ S := by
  refine ⟨fun h => or_iff_not_imp_left.mpr (fun a => s.meet.le ⟨not_not.mp a,h⟩),?_⟩
  exact fun h => h.elim (fun a => (s.cover.ge hx).resolve_left a) (fun a => s.inR a)

/-- Isolate the face from every other boundary component of B, and
simultaneously from the compact set C. -/
theorem isolate (s : Decomposition X A B S) (c : IsCompact C) (sc : Disjoint S C) :
    ∃ U : Region, IsOpen U ∧ S ⊆ U ∧ bd4 B ∩ U ⊆ S ∧ Disjoint U C := by
  obtain ⟨W,hw,e⟩ := relative_inside (X := X) Subset.rfl s.ambient
  exact ⟨W \ C,hw.sdiff c.isClosed,
    fun _ h => ⟨(e.le (s.interior h)).2,disjoint_left.mp sc h⟩,
    fun _ h => s.faceR.le ⟨h.1,e.ge ⟨s.subR h.1.1,h.2.1⟩⟩,disjoint_sdiff_left⟩

/-- Near the face, a boundary-preserving embedding is a local
diffeomorphism into the specified side. -/
theorem near (s : Decomposition X A B S) (t : Decomposition Y A' B' S')
    (c : IsCompact C) (sc : Disjoint S C) (dc : D ⊆ C)
    (h : IsEmb g (B \ D) B') (e : g '' S = S') (hx : x ∈ S) :
    NearDiff g B B' x := by
  obtain ⟨U,hu,su,bu,uc⟩ := s.isolate c sc
  exact near_of_face (K := B \ D) s.right t.right hu ⟨s.inR hx,su hx⟩
    (fun _ hy => ⟨hy.1,fun k => disjoint_left.mp uc hy.2 (dc k)⟩) sdiff_subset h
    (fun _ hy => t.onR (e.le (mem_image_of_mem g (bu hy))))

theorem near_left (s : Decomposition X A B S) (t : Decomposition Y A' B' S')
    (h : IsEmb f A A') (e : f '' S = S') (hx : x ∈ S) :
    NearDiff f A A' x :=
  s.swap.near t.swap isCompact_empty (by simp) Subset.rfl (by rw [sdiff_empty]; exact h) e hx

end Decomposition
end Brunnian.Partner
