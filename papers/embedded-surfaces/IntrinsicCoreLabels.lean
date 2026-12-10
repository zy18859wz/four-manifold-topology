import IntrinsicChronology

/-! The based loops recovered by the exterior automorphisms are the turns
of the actual core circles of the very same surgery sites. -/
noncomputable section
open Set Function OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History
open RecognizedTower SurgerySpan RimIncidence RoofStep Labels
variable {S : ClosedOriented 2}

def Site.coreCurve (A : Site S) : ParamCurve S where
  curve:=AnnularCut.core A.cylinder
  embedded:=A.cylinder_open.isEmbedding.comp (isEmbedding_prodMkLeft (0:ℝ))

namespace MarkedSite
variable {I : Type} {labels : I → MarkedGroup.{0}} {knots : ∀ i,KnotDatum (labels i)} {q : S.carrier}
  (M : MarkedSite labels knots q)

/-- The exact common-basepoint entry has a representative obtained by
following one path to the core and turning once in its given orientation. -/
theorem based_core : ∃ d : BasedCurve S q, d.toParamCurve=M.site.coreCurve ∧ d.element=M.entry.cut.curve := by
  let A:=M.site
  let c:=A.coreCurve
  let v : Path ((1:Circle),-A.cutoff.d-1) ((1:Circle),(0:ℝ)) :=
    PathConnectedSpace.somePath _ _
  let p : Path A.nativeBank (c.curve 1) := v.map A.cylinder.continuous
  have core := AnnularCut.positiveCore_inside A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le
    (AnnularCut.thick_connected A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le M.marking.connected)
    M.marking.essential p (fun t=>⟨v t,rfl⟩)
  obtain ⟨u,eqn⟩ : ∃ u : Path q A.nativeBank, M.entry=CutSite.rebaseEntry (rebase u) M.native := ⟨_,rfl⟩
  let d : BasedCurve S q := ⟨c,.mk u ▷ .mk p⟩
  refine ⟨d,rfl,?_⟩
  rw [eqn,CutSite.entry_curve]
  change d.element=rebase u M.marking.cut.curve
  rw [M.marking.curve,←show rebase p (meridian c.curve 1)=HNNLongitude.curve _ _ from core]
  apply toPathClass_injective
  simp [d,BasedCurve.element,ParamCurve.turn,rebase,DisjointMeridian.atStart,meridian,Path.Homotopic.Quotient.trans_assoc]
  rfl

theorem core_nonseparating : Nonseparating S M.site.coreCurve.cls :=
  ⟨M.site.coreCurve.image,rfl,M.marking.connected.isConnected⟩

end MarkedSite
variable {I : Type} {labels : I → MarkedGroup.{0}} {knots : ∀ i,KnotDatum (labels i)} {q : S.carrier}
  {X : ClosedOriented 4}

theorem Embedded.intrinsic_core_stabilizer (B : Embedded S X) (n : B.NormalizedAt q)
    (faith : Injective (B.push q)) (tf : IsMulTorsionFree (Exterior B q))
    (L : List (MarkedSite labels knots q)) (d₀ : Loops S.carrier q)
    (clean : PowerTransport.Clean (Boundary.meridian B.tube.boundary q) (B.push q d₀))
    (reflection : CurveRecovery.reflectsCyclicConjugates (B.push q) d₀)
    (first : ∀ e∈(L.map MarkedSite.entry).head?,IsConj d₀ e.cut.curve ∨ IsConj d₀⁻¹ e.cut.curve)
    (linked : L.IsChain MarkedSite.Linked) (unique : (L.map MarkedSite.label).Nodup)
    (sep : DistinctLabels labels) (absent : ∀ i,Absent (B.state q n).toMarkedGroup (labels i))
    (simple : SimpleIsotopy S) :
    let Y:=B.perform (L.map MarkedSite.site)
    (∃ k≠1,PositiveMeridianClasses.classes Y.surfaceIn (Y.section q)={k}) →
    let H:=stabilizer S (L.map fun M=>M.site.coreCurve.cls)
    topExtendable Y.surfaceIn≤H ∧ smoothExtendable Y.surfaceIn≤H ∧
       (H=⊥ → topExtendable Y.surfaceIn=⊥ ∧ smoothExtendable Y.surfaceIn=⊥) := by
  classical
  choose d eqn he using fun M : MarkedSite labels knots q => M.based_core
  have cls (M) : (d M).cls=M.site.coreCurve.cls := congrArg ParamCurve.cls (eqn M)
  have nonsep : ∀ c∈L.map d,Nonseparating S c.cls := by
    intro c hc; obtain ⟨M,_,rfl⟩:=List.mem_map.mp hc
    rw [cls]; exact M.core_nonseparating
  have matchCore : ∀ c∈L.map d,∃ M∈L,IsConj c.element M.entry.cut.curve ∨ IsConj c.element⁻¹ M.entry.cut.curve := by
    intro c hc; obtain ⟨M,hm,rfl⟩:=List.mem_map.mp hc
    exact ⟨M,hm,Or.inl ((he M) ▸ IsConj.refl _)⟩
  have clist : (L.map d).map (fun c=>c.cls)=L.map (fun M=>M.site.coreCurve.cls) := by
    rw [List.map_map]; apply List.map_congr_left; intro M _; exact cls M
  have result := B.intrinsic_extendable labels knots q n faith tf L d₀ clean reflection first linked unique sep absent
    (L.map d) simple nonsep matchCore
  simpa only [clist] using result

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.MarkedSite.based_core
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.intrinsic_core_stabilizer
