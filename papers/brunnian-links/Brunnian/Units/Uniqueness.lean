module

public import Brunnian.Units.FixedGluing
public import Brunnian.Units.PairMotion

/-!
# Independence of the oriented ball charts

When two changes of charts have been realized on the summands, the two
resulting pair maps agree on the whole summing sphere. Collar straightening
on the second side makes the map smooth across that sphere. Both
summands may lie in arbitrary connected closed smooth four-manifolds.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function Partner FixedGluing

variable {X Y P Q : Four} {K : Tubed X} {L : Tubed Y} {f g : V → V}

/-- Glue two prescribed diffeomorphisms of pairs that match all
parameters of the cutting disks. -/
theorem FixedGluing.compare (r : RoundInputs) (p : PairPaste)
    (hx : X.Closed) (cp : P.Closed) (cq : Q.Closed)
    (D : SumDiagram X.pts Y.pts P.pts) (E : SumDiagram X.pts Y.pts Q.pts)
    (kd : CutsDisk K D.leftBall) (ld : CutsDisk L D.rightBall)
    (ke : CutsDisk K E.leftBall) (le : CutsDisk L E.rightBall)
    (sd : SmoothCore (joined K L D) P.pts) (se : SmoothCore (joined K L E) Q.pts)
    (hf : IsDiff f X.pts X.pts) (fk : f '' K.knot = K.knot)
    (ef : EqOn (f ∘ D.leftBall) E.leftBall (disk 4))
    (hg : IsDiff g Y.pts Y.pts) (gl : g '' L.knot = L.knot)
    (eg : EqOn (g ∘ D.rightBall) E.rightBall (disk 4)) :
    ∃ d, IsDiff d P.pts Q.pts ∧ d '' joined K L D = joined K L E := by
  let A := punctured X.pts D.leftBall
  let T := punctured K.knot D.leftBall
  have neat : NeatCut A T :=
    ⟨X,K.knot,D.leftBall,hx,K.smooth_core,emb_region D.first,kd,rfl,rfl⟩
  obtain ⟨ma,ca,face⟩ := puncture_facts r hx D.first
  have hd := outside r hx D
  have he := outside r hx E
  obtain ⟨q,hq,ql,_⟩ := hd.inverse_exists
  have l := map_piece D.first hf ef
  have h := map_piece D.second hg eg
  have el := E.inl.comp l.toIsEmb
  have left : (E.left ∘ f) '' int4 A = E.left '' int4 (punctured X.pts E.leftBall) := by
    rw [image_comp,show f '' int4 A = _ from l.image_inside 4]
  have right : IsDiff (E.right ∘ g ∘ q) (P.pts \ D.left '' int4 A)
      (Q.pts \ (E.left ∘ f) '' int4 A) := by
    rw [left]
    exact he.comp (h.comp hq)
  have fit : EqOn ((E.right ∘ g ∘ q) ∘ D.left) (E.left ∘ f) (bd4 A) := by
    unfold A
    rw [face]
    rintro _ ⟨t,ht,rfl⟩
    have hr := Neck.sphere_in_outside r (emb_region D.second) ht
    have h₁ : f (D.leftBall t) = E.leftBall t := ef (r.ballFace.ge ht).1
    have h₂ : g (D.rightBall t) = E.rightBall t := eg (r.ballFace.ge ht).1
    simp only [comp_apply]
    rw [seam r D ht,ql hr,h₂,h₁,seam r E ht]
  have insideCore : (E.left ∘ f) '' T = joined K L E ∩ (E.left ∘ f) '' A := by
    unfold T A
    rw [image_comp,image_comp,map_core D.first hf fk ef,l.image]
    exact left_core r E ke le
  have qr : q '' (joined K L D \ D.left '' int4 A) = punctured L.knot D.rightBall := by
    unfold A
    rw [← right_core r hx D kd ld,← image_comp,
      image_congr (show EqOn (q ∘ D.right) id (punctured L.knot D.rightBall)
        from fun _ hz => ql (sdiff_subset_sdiff_left L.knot_subset hz)),image_id]
  have outsideCore : (E.right ∘ g ∘ q) '' (joined K L D \ D.left '' int4 A) =
      joined K L E \ (E.left ∘ f) '' int4 A := by
    rw [left,image_comp,image_comp,qr,map_core D.second hg gl eg]
    exact right_core r hx E ke le
  obtain ⟨d,ed,_,hit⟩ := p cp cq ma ca neat D.inl el right fit sd se (left_core r D kd ld)
    insideCore outsideCore
  exact ⟨d,ed,hit⟩

/-- The independent comparison requires no relation between the ambient
orientations of different summands. The two choices on each *one* must
have the same prescribed sense. -/
theorem compare_oriented_sums (r : RoundInputs)
    (t : PairMotion) (p : PairPaste) (hx : X.Closed) (cy : Y.Closed)
    (cp : P.Closed) (cq : Q.Closed)
    (D : SumDiagram X.pts Y.pts P.pts) (E : SumDiagram X.pts Y.pts Q.pts)
    (od : OrientedSum K L D) (oe : OrientedSum K L E)
    (sd : SmoothCore (joined K L D) P.pts) (se : SmoothCore (joined K L E) Q.pts) :
    ∃ d, IsDiff d P.pts Q.pts ∧ d '' joined K L D = joined K L E := by
  obtain ⟨f,hf,fk,ef⟩ := OrientedBall.matching t r.ballCompact hx (by norm_num)
    (emb_region D.first) (emb_region E.first) od.first oe.first
  obtain ⟨g,hg,gl,eg⟩ := OrientedBall.matching t r.ballCompact cy (by norm_num)
    (emb_region D.second) (emb_region E.second) od.second oe.second
  exact FixedGluing.compare r p hx cp cq D E od.first.cut od.second.cut
    oe.first.cut oe.second.cut sd se hf fk ef hg gl eg

/-- Well-definedness for two standard ambient spheres. -/
theorem sum_independence (r : RoundInputs) (t : PairMotion)
    (p : PairPaste) : SumIndependence :=
  fun hx cp cq _ _ _ D E od oe =>
    compare_oriented_sums r t p (r.closed hx) (r.closed hx) cp cq D E od oe

end Brunnian.KnotUnits
