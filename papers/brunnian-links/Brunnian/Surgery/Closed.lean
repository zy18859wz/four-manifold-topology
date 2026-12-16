module

public import Brunnian.Geometry.Reassembly
public import Brunnian.Partner.Openness
public import Brunnian.Essential.Outside
public import Brunnian.Basis.Collars

/-! # Compactness and absence of boundary after surgery -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

variable {X Y : Four} {ι : Type} [Finite ι] {u v : ι → V → V} {p : V → V} {H : Region}

theorem Tubes.compact_drill (h : Tubes H X.pts u) (hx : X.Compact) (hc : IsCompact H) :
    IsCompact (drill H X.pts u) := by
  obtain ⟨U,ho,he⟩ := Partner.relative_inside h.solids_sub X.manifold
  have he' : int4 (solids H u) = X.pts ∩ U := he
  have eq : X.pts \ (X.pts ∩ U) = X.pts ∩ Uᶜ := by
    ext x
    simp only [mem_sdiff,mem_inter_iff,mem_compl_iff]
    tauto
  rw [h.drill_eq hc,he',eq]
  exact IsCompact.inter_right hx ho.isClosed_compl

theorem Tubes.inside_drill (h : Tubes H X.pts u) (hc : IsCompact H)
    {x : V} (hx : x ∈ int4 X.pts) (ht : x ∉ solids H u) :
    x ∈ int4 (drill H X.pts u) := by
  apply Partner.inside_of_agree hx (h.compact hc).isClosed.isOpen_compl ht
  rw [h.drill_eq hc]
  ext y
  exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,fun e => z.2 (inside_subset e)⟩,z.2⟩⟩

theorem CircleSurgery.compact (s : CircleSurgery X.pts Y.pts u v p) (h : X.Compact)
    (hh : IsCompact handle) (hc : IsCompact cap) : Y.Compact := by
  have c := (s.old.compact_drill h hh).image_of_continuousOn s.outside.smooth.continuousOn
  rw [s.outside.image] at c
  unfold Body.Compact
  rw [← s.new.cover hc]
  exact (s.new.compact hc).union c

theorem CircleSurgery.closed (s : CircleSurgery X.pts Y.pts u v p) (hx : X.Closed)
    (hh : IsCompact handle) (hc : IsCompact cap) (hf : bd4 handle = seam) : Y.Closed := by
  refine ⟨s.compact hx.1 hh hc,eq_empty_of_forall_notMem fun y hy => ?_⟩
  have hs : y ∉ solids cap v := by
    intro hm
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hm
    exact hy.2 ((s.new.emb i).maps hz)
  obtain ⟨x,hd,rfl⟩ := s.outside.onto ((s.new.cover hc).ge hy.1 |>.resolve_left hs)
  have ht : x ∉ solids handle u := by
    intro hu
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp ((s.old.boundary hh).le ((s.old.meet hh).le ⟨hu,hd⟩))
    apply hs
    exact mem_iUnion.mpr ⟨i,z,seam_subset_cap (hf.le hz),(s.seamEq i z (hf.le hz)).symm⟩
  have hi : x ∈ int4 X.pts := (Body.int_eq_of_closed hx).ge (drill_subset hd)
  have f := Partner.emb_target s.outside.toIsEmb drill_subset
  exact hy.2 (f.maps_inside Y.manifold (s.old.inside_drill hh hi ht))

theorem closedSurgery (S : Basis.Shapes) : ClosedSurgery := by
  intro ι _ X Y u v p s hx
  exact s.closed hx S.handleCpt S.capCpt S.handleFace

end Brunnian
