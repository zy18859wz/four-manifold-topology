import ArcMarkedComparison
import IntrinsicChronology

/-! Free homotopy of the next geometric circle to the spanning-arc circuit
supplies the moving basepoint and the signed link in the chronological tower. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open RecognizedTower LabelFreeLoops Labels SurgerySpan RoofStep RimIncidence
variable {X : Type} [TopologicalSpace X]

/-- Evaluation of a free homotopy at the initial point provides the
basepoint track, including when the two loops have different basepoints. -/
theorem track {x y : X} (p : Path x x) (q : Path y y) (h : Joined (forget p) (forget q)) :
    ∃ c : Path x y, .mk p = (.mk c : Arrow _ _) ▷ .mk q ▷ (.mk c : Arrow _ _).symm := by
  obtain ⟨l⟩:=h
  let H : p.toContinuousMap.Homotopy q.toContinuousMap :=
    { toFun t := (l t.1).val t.2
      continuous_toFun := continuous_eval.comp
        (((continuous_subtype_val.comp l.continuous).comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun t => congrArg (fun k : FreeLoop X => k.val t) l.source
      map_one_left := fun t => congrArg (fun k : FreeLoop X => k.val t) l.target }
  let c := (H.evalAt 0).cast p.source.symm q.source.symm
  refine ⟨c,?_⟩
  have hnat := (Path.Homotopic.map_trans_evalAt H (Path.id)).pathCast p.source.symm q.target.symm
  have lhs : ((Path.id.map p.continuous).trans (H.evalAt 1)).cast p.source.symm q.target.symm=p.trans c := by
    ext t
    simp only [Path.cast_coe,Path.trans_apply]
    split_ifs
    · rfl
    · exact ((l _).property).symm
  have rhs : ((H.evalAt 0).trans (Path.id.map q.continuous)).cast p.source.symm q.target.symm=c.trans q := by
    ext t
    simp only [Path.cast_coe,Path.trans_apply]
    split_ifs <;> rfl
  rw [lhs,rhs] at hnat
  have eqn : (.mk p : Arrow _ _) ▷ .mk c=(.mk c : Arrow _ _) ▷ .mk q:=Path.Homotopic.Quotient.eq.mpr hnat
  rw [←Path.Homotopic.Quotient.trans_assoc,←eqn,Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.trans_refl]

theorem free_transport {x y : X} (p : Loops X x) (q : Loops X y)
    (h : freeClass (toPathClass p)=freeClass (toPathClass q)) :
    ∃ c : Path x y,rebase c q=p := by
  have lift (a : Loops X x) : (Path.Homotopic.Quotient.mk (_root_.Quotient.out (toPathClass a)) : Arrow _ _)=toPathClass a :=
    _root_.Quotient.out_eq _
  have hp := lift p
  have hq : (Path.Homotopic.Quotient.mk (_root_.Quotient.out (toPathClass q)) : Arrow _ _)=toPathClass q:=_root_.Quotient.out_eq _
  rw [←hp,←hq] at h
  obtain ⟨c,eqn⟩:=track _ _ (_root_.Quotient.exact h)
  refine ⟨c,?_⟩
  apply toPathClass_injective
  rw [hp,hq] at eqn
  exact eqn.symm

variable {S : ClosedOriented 2} {I : Type} {labels : I→MarkedGroup.{0}}
  {knots : ∀ i,KnotDatum (labels i)} {q : S.carrier}
  (M N : MarkedSite labels knots q)
local notation "nextCut" => N.native.cut
variable (a : Span M.site M.marking.connected)

def coreLead (A : Site S) : Path A.nativeBank (AnnularCut.core A.cylinder 1) :=
  (((Path.refl (1:Circle)).prod (Path.segment (-A.cutoff.d-1:ℝ) 0))).map A.cylinder.continuous

theorem free_core : freeClass (toPathClass (nextCut).curve)=
    freeClass ((toPathClass ((winding (1:Circle)).symm (.ofAdd 1))).map (AnnularCut.core N.site.cylinder)) := by
  let D:=N.site
  let p:=coreLead D
  have interior (t : unitInterval) : p t∈range D.cylinder := ⟨_,rfl⟩
  have pos:=AnnularCut.positiveCore_inside D.cylinder D.cylinder_open D.cutoff.d D.cutoff.hd.le
    (AnnularCut.thick_connected D.cylinder D.cylinder_open D.cutoff.d D.cutoff.hd.le N.marking.connected)
    N.marking.essential p interior
  change freeClass (toPathClass N.marking.cut.curve)=_
  rw [show N.marking.cut.curve = rebase p (meridian (AnnularCut.core D.cylinder) 1) from N.marking.curve.trans pos.symm]
  exact freeClass_whisker (.mk p) ((toPathClass ((winding (1:Circle)).symm (.ofAdd 1))).map (AnnularCut.core D.cylinder))

/-- Signed ordinary free homotopy of the next parametrized core to the
radial crossing followed by the inverse spanning arc. -/
theorem linked (change : M.marking.bankChange=bankChange M.site M.marking.connected a)
    (matchArc :
      let s := (toPathClass ((winding (1:Circle)).symm (.ofAdd 1))).map (AnnularCut.core N.site.cylinder)
      freeClass s=freeClass (toPathClass (circuit M.site M.marking.connected a)) ∨
        freeClass s=freeClass (toPathClass (circuit M.site M.marking.connected a)⁻¹)) :
    M.Linked N := by
  rcases matchArc with h|h
  · obtain ⟨p,e⟩:=free_transport (circuit M.site M.marking.connected a) (nextCut).curve ((free_core N).trans h).symm
    refine ⟨p,follows M.site M.marking.connected a M.marking change _ 1 (Or.inl ?_)⟩
    simpa only [CutSite.entry_curve,map_one,MulAut.one_apply] using e
  · obtain ⟨p,e⟩:=free_transport (circuit M.site M.marking.connected a)⁻¹ (nextCut).curve ((free_core N).trans h).symm
    refine ⟨p,follows M.site M.marking.connected a M.marking change _ 1 (Or.inr ?_)⟩
    simpa only [CutSite.entry_curve,map_one,MulAut.one_apply] using e

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.track
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.free_transport
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.free_core
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.linked
