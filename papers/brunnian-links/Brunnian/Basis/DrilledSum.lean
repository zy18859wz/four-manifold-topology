module

public import Brunnian.Basis.Surgery
public import Brunnian.Partner.LinkCut

/-!
# Drilling a basis family leaves a connected sum of solid handles

The product model supplies a second solid handle in each summand.
Restrict the original two maps of the punctured summands and check the
complete overlap, including the parametrized cutting spheres.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

theorem IsSum.first_congr {X Y Z W : Region} (h : IsSum X Y Z)
    (e : Diffeomorphic X W) : IsSum W Y Z := by
  obtain ⟨d⟩ := h
  obtain ⟨f,hf⟩ := e
  obtain ⟨u,hu,l,r⟩ := hf.inverse_exists
  have a := Basis.into_region d.first
  have q : IsDiff u (W \ (f ∘ d.leftBall) '' int4 (disk 4))
      (X \ d.leftBall '' int4 (disk 4)) := by
    refine hu.sdiff ((image_mono inside_subset).trans
      (hf.toIsEmb.comp a).maps.image_subset) ?_
    rw [image_image]
    exact image_congr fun _ hx => l (a.maps (inside_subset hx))
  refine ⟨⟨f ∘ d.leftBall,d.rightBall,d.left ∘ u,d.right,
    (hf.on_inside 4).toIsEmb.comp d.first,d.second,d.inl.comp q.toIsEmb,d.inr,?_,?_⟩⟩
  · rw [image_comp,q.image,d.cover]
  · intro x hx y hy
    rw [comp_apply,d.overlap _ (q.maps hx) _ hy]
    constructor
    · rintro ⟨z,hz,hz',hzy⟩
      exact ⟨z,hz,(congrArg f hz').trans (r hx.1),hzy⟩
    · rintro ⟨z,hz,rfl,hzy⟩
      exact ⟨z,hz,(l (a.maps (Basis.sphere_disk 3 hz))).symm,hzy⟩

namespace Basis.Position

variable {ι : Type} {N X : Four} {s : ℕ} {u : ι → V → V} {i : ι}
    (T : Position N X s u i)

theorem rest_all : T.rest univ = drill handle T.S.Z.pts T.S.W.u := drill_univ _ _ _

theorem cut_first :
    IsEmb T.S.D.leftBall (disk 4) (int4 (product13 \ T.S.P.t '' int4 handle)) := by
  have h : Tubes handle product13 (fun _ : Unit => T.S.P.t) :=
    ⟨fun _ => T.S.P.emb,fun _ _ b => (b rfl).elim⟩
  have m : ManifoldDim 4 product13 := T.S.P.pts ▸ T.S.P.P.manifold
  have e := (h.exterior m standard_shapes.handleMan standard_shapes.handleCpt).2.1
  rw [drill_single,iUnion_const] at e
  rw [e]
  exact T.S.D.first.restrict Subset.rfl fun x hx =>
    ⟨T.S.D.first.maps hx,disjoint_left.mp T.S.leftOff ⟨x,hx,rfl⟩⟩

variable [Finite ι]

theorem cut_second : IsEmb T.S.D.rightBall (disk 4) (int4 (T.rest univ)) := by
  rw [T.rest_all,(T.S.W.tubes.exterior T.S.Z.manifold standard_shapes.handleMan
    standard_shapes.handleCpt).2.1]
  refine T.S.D.second.restrict Subset.rfl fun x hx => ⟨T.S.D.second.maps hx,?_⟩
  intro h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  exact disjoint_left.mp (T.S.rightOff j) ⟨x,hx,rfl⟩ hj

def drilledDiagram : SumDiagram (product13 \ T.S.P.t '' int4 handle)
    (T.rest univ) (drill handle X.pts u) := by
  have e := T.pieces (mem_univ i)
  rw [drill_univ] at e
  refine ⟨T.S.D.leftBall,T.S.D.rightBall,T.S.D.left,T.S.D.right,T.cut_first,T.cut_second,
    T.S.D.inl.restrict T.strip_sub ?_,T.S.D.inr.restrict (T.domain_sub univ) ?_,
    e,?_⟩
  · exact fun x hx => (e.le (Or.inl ⟨x,hx,rfl⟩))
  · exact fun x hx => (e.le (Or.inr ⟨x,hx,rfl⟩))
  · exact fun x hx y hy => T.S.D.overlap x (T.strip_sub hx) y (T.domain_sub univ hy)

theorem drilled_sum : IsSum handle (drill handle T.S.Z.pts T.S.W.u) (drill handle X.pts u) := by
  rw [← T.rest_all]
  exact IsSum.first_congr ⟨T.drilledDiagram⟩ (Diffeomorphic.symm ⟨_,T.S.P.exterior⟩)

end Basis.Position
end Brunnian
