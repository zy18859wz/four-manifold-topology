module

public import Brunnian.Branched.Split

/-!
# Recovering the surgery of the covering link

Operate on the single handle of the full link bearing the label none.
The target is an ordinary surgery of the remaining sphere tubes. We
construct its diagram on the nose, by restoring the cap to the common
exterior and matching its boundary values.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Set Function CoverGroups

variable {ι : Type} [Finite ι] {Y : Four} {w r : V → V}

theorem recover_diagram (H : Inputs) (F : LinkData (Option ι))
    (op : Surgery F.Y.pts Y.pts (F.v none) w r) :
    ∃ f, CircleSurgery Y.pts (sphere 4) (retained F.v r) (F.u ∘ some) f := by
  have hy := H.closed op F.closed
  have hret := retained_tubes F.surgery.old hy op
  have hsub := F.tubes.reindex (Option.some_injective _)
  let R := drill handle Y.pts (retained F.v r)
  let S := drill cap (sphere 4) (F.u ∘ some)
  have hmR : ManifoldDim 4 R := by
    obtain ⟨T,_,ht,_⟩ := H.surgery.drillIso Y hret
    unfold R
    exact ht ▸ T.manifold
  have hmS : ManifoldDim 4 S := by
    obtain ⟨T,ht⟩ := link_of_tubes H.links hsub
    have he := T.Xpts
    rw [ht] at he
    unfold S
    exact he ▸ T.X.manifold
  have hw : IsEmb w cap (int4 R) := by
    refine op.beltTube.restrict Subset.rfl (fun z hz =>
      interior_off hret H.shapes.handleCpt (op.beltTube.maps hz) (fun j hj => ?_))
    exact disjoint_left.mp (cap_avoids H.shapes F.surgery.old op j) hj ⟨z,hz,rfl⟩
  have hb : IsEmb (F.u none) cap (int4 S) := none_emb F.tubes H.shapes.capCpt
  obtain ⟨k,hk,hkr,_⟩ := (retained_outside F.surgery.old op).inverse_exists
  have hf : IsDiff (F.p ∘ k) (R \ w '' int4 cap) (S \ F.u none '' int4 cap) := by
    unfold S
    rw [← drill_option,← F.Xpts]
    exact F.outside.comp hk
  have he (z : V) (hz : z ∈ bd4 cap) : (F.p ∘ k) (w z) = F.u none z := by
    rw [H.shapes.capFace] at hz
    have ht := Basis.edge_drill F.surgery.old none
      (show z ∈ bd4 handle from H.shapes.handleFace.symm ▸ hz)
    have eq : r (F.v none z) = w z := op.seamEq () z hz
    rw [comp_apply,← eq,hkr ht,F.surgery.seamEq none z hz]
  obtain ⟨f,hf',hfp⟩ := Basis.fill H.attach hmR hmS H.shapes.capMan H.shapes.capCpt hw hb hf he
  refine ⟨f,hret,hsub,hf',fun j z hz => ?_⟩
  have ht := Basis.edge_drill F.surgery.old (some j)
    (show z ∈ bd4 handle from H.shapes.handleFace.symm ▸ hz)
  have heq := hfp ((retained_outside F.surgery.old op).maps ht)
  exact heq.trans ((congrArg F.p (hkr ht)).trans (F.surgery.seamEq (some j) z hz))

/-- The result of the single operation is used as the actual closed
ordinary surgery of the covering link, with the remaining sphere labels. -/
theorem recover (H : Inputs) (F : LinkData (Option ι)) :
    ∃ L : LinkData ι, (∀ t, L.u t = F.u (some t)) ∧
      ∃ v p, Surgery F.Y.pts L.Y.pts (F.v none) v p := by
  have ht : Tubes handle F.Y.pts (fun _ : Unit => F.v none) :=
    ⟨fun _ => F.surgery.old.emb none,fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
  obtain ⟨Z,w,r,hs⟩ := H.surgery.construct F.Y ht
  have op : Surgery F.Y.pts Z.pts (F.v none) (w ()) r := hs
  obtain ⟨f,hf⟩ := recover_diagram H F op
  obtain ⟨L,hY,hL,_⟩ := link_of_surgery H.links (H.closed op F.closed) hf
  exact ⟨L,fun t => congrFun hL t,w (),r,by rw [hY]; exact op⟩

theorem lift_surgery {D : LinkData ι} {i : ι} {d : ℕ} [NeZero d] {q : V → V}
    (H : Inputs) (W : FullSystem D i d q) :
    ∃ L : LinkData (SheetLabel i d), (∀ t, L.u t = W.F.u (some t)) ∧
      Nonempty (SurgeryLift D i d q W.F L) := by
  obtain ⟨L,hL,hop⟩ := recover H W.F
  obtain ⟨C⟩ := W.ordinary H
  exact ⟨L,hL,⟨⟨C.P,C.degree,C.exterior,fun _ hz => C.seamEq H.shapes none hz,
    fun t _ hz => C.seamEq H.shapes (some t) hz,hop⟩⟩⟩

end Brunnian.Branched
