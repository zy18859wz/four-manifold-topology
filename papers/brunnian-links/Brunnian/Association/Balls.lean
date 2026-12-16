module

public import Brunnian.Background.Disks
public import Brunnian.Background.Sums

/-!
# Locating a summing ball in one punctured summand

For a sum P # (Q # N), arrange the ball on the second side in the
interior of the punctured Q. Pull its full parametrization back to Q.
The result is disjoint from the ball already used for Q # N.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Association

open Set Function KnotUnits

variable {P Q N X Y : Four} {a : V → V}

theorem puncture_inside (c : Q.Closed) (h : IsEmb a (disk 4) (int4 Q.pts)) :
    int4 (punctured Q.pts a) = Q.pts \ a '' disk 4 := by
  have t : Tubes (disk 4) Q.pts (fun _ : Unit => a) :=
    ⟨fun _ => h,fun _ _ ne => (ne rfl).elim⟩
  have e := (t.exterior Q.manifold standard_shapes.diskMan standard_shapes.diskCpt).2.1
  rw [drill_single,iUnion_const,Basis.closed_int c] at e
  exact e

theorem puncture_nonempty (c : Q.Closed) (h : IsEmb a (disk 4) (int4 Q.pts)) :
    (int4 (punctured Q.pts a)).Nonempty := by
  obtain ⟨S,hs,_⟩ := sphere_body (n := 3) (by decide) (by decide)
  have e := Basis.ball_edge standard_shapes h (hs.le S.base.property)
  have m := (FixedGluing.puncture_facts standard_round_inputs c h).1
  obtain ⟨x,hx,_⟩ := Partner.interior_near m isOpen_univ ⟨e,mem_univ _⟩
  exact ⟨x,hx⟩

theorem position_ball (m : Basis.BallMotion) (cq : Q.Closed) (cy : Y.Closed)
    (s : SumDiagram Q.pts N.pts Y.pts) (d : SumDiagram P.pts Y.pts X.pts) :
    ∃ (e : SumDiagram P.pts Y.pts X.pts) (b : V → V),
      IsEmb b (disk 4) (int4 Q.pts) ∧
      Disjoint (s.leftBall '' disk 4) (b '' disk 4) ∧
      EqOn (s.left ∘ b) e.rightBall (disk 4) := by
  obtain ⟨U,hu,eu⟩ := s.inl.open_inside Y.manifold
  have ne : (U ∩ Y.pts).Nonempty := by
    rw [inter_comm,← eu]
    exact (puncture_nonempty cq s.first).image _
  have empty : Tubes cap Y.pts (fun _ : Empty => id) :=
    ⟨fun i => i.elim,fun i => i.elim⟩
  obtain ⟨g,hg,_,a⟩ := m cy empty d.second (fun i => i.elim) U hu ne (fun i => i.elim)
  obtain ⟨e,_,he⟩ := Basis.move_balls d (IsDiff.id _) hg
  have sub : e.rightBall '' disk 4 ⊆ s.left '' int4 (punctured Q.pts s.leftBall) := by
    rw [show s.left '' int4 (punctured Q.pts s.leftBall) = _ from eu]
    refine subset_inter (Basis.into_region e.second).maps.image_subset ?_
    rw [he,image_comp]
    exact a
  have k := s.inl.onto_image.restrict_image
    (show int4 (punctured Q.pts s.leftBall) ⊆ _ from inside_subset)
  obtain ⟨w,hw,_,r⟩ := k.inverse_exists
  have h := hw.toIsEmb.comp (e.second.restrict Subset.rfl (mapsTo_iff_image_subset.mpr sub))
  rw [puncture_inside cq s.first] at h
  refine ⟨e,_,h.restrict Subset.rfl (fun x hx => (Basis.closed_int cq).ge (h.maps hx).1),
    disjoint_right.mpr ?_,fun x hx => r (sub ⟨x,hx,rfl⟩)⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (h.maps hx).2

end Brunnian.Association
