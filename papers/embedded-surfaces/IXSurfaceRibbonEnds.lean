import IXSurfaceRibbonGerm
import IXSurfaceRibbonMotion
import IXPageReaderDegree

/-! The original uniform endpoint-chart law, including arbitrary points of
both boundary circles and arbitrary properly embedded spanning arcs. -/
noncomputable section
open Set Function Topology ContinuousMap Filter
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace EmbeddedSurfaces.Geometry.PhaseIX.Bordered.FreeEnds
open Rim Rim.History ArcMarked Seed ProductMarking PageBoundary BoundaryCircles SurfaceBanks SurfaceSlit PhaseVIII
open SpanningArc
open private Relative.endTime Relative.transition_eq from VIIIRelativeSurface
open private bank_perim from IXArcPlacement

private def reference {r : ℕ} (J : Arc.Strip r) : Relative.EndCharts (perimeter (2*r+1)) :=
  ⟨Relative.trace J,Relative.trace_open J⟩

private theorem positive {r : ℕ} (J L : Arc.Strip r) (v : Bool→Circle≃ₜCircle) (c : Center J L)
    (deg : ∀ b,signedDegree (v b:C(_,_))=.ofAdd 1)
    (along : ∀ b s,s∈Icc (-1:ℝ) 1 → v b (Arc.Coordinates J b s)=Arc.Coordinates L b s) :
    Relative.PositiveEnds (reference J) L := by
  intro b
  let T:=Relative.transition (reference J) L b
  have zero : (0:ℝ)∈T.source := by
    refine ⟨mem_univ _,?_⟩
    change ((Relative.trace_open J b).toOpenPartialHomeomorph (Relative.trace J b)) 0 ∈ ((Relative.trace_open L b).toOpenPartialHomeomorph (Relative.trace L b)).target
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target,IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    exact ⟨0,(c b).symm⟩
  have atPt (t : ℝ) (ht : t∈T.source) : Relative.trace L b (T t)=Relative.trace J b t :=
    Relative.transition_eq (reference J) L b ht
  have val : T 0=0 := (Relative.trace_open L b).injective ((atPt 0 zero).trans (c b))
  have inject : Injective (Arc.Coordinates J b):=fun x y eqn=>congrArg Prod.snd
    (J.embed.injective ((read J b x).symm.trans ((congrArg (model r _) eqn).trans (read J b y))))
  let f := Arc.Coordinates J b
  have fixed : v b (f 0)=f 0 :=
    (along b 0 (by constructor <;> norm_num)).trans (congrArg (fun w=>(Arc.coords r w).2) (c b).symm)
  refine ⟨zero,val,RibbonOrder.increasing inject (v b) (deg b) fixed T zero val ?_⟩
  have near : ∀ᶠ t in 𝓝 (0:ℝ),T t∈Ioo (-1:ℝ) 1 :=
    (T.continuousAt zero) (isOpen_Ioo.mem_nhds (by rw [val];constructor <;> norm_num))
  filter_upwards [T.open_source.mem_nhds zero,near] with t mem small
  exact (along b (T t) ⟨small.1.le,small.2.le⟩).trans (congrArg (fun w=>(Arc.coords r w).2) (atPt t mem))

private theorem make {r : ℕ} (N : ProperArcNeighborhoods) (surf : Ordinary (perimeter (2*r+1)))
    {x y : Page (2*r+1)} (a : Path x y) (ax : x∈perimeter _) (ay : y∈perimeter _)
    (ea : IsEmbedding a) (pa : Proper a) : ∃ J : Arc.Strip r, ∀ t : I,J.chart (t,0)=a t := by
  apply parametrize N surf a.toContinuousMap ea
  intro t
  constructor
  · intro h;by_contra! bad
    exact pa t (lt_of_le_of_ne t.2.1 (fun e=>bad.1 (Subtype.ext e.symm)))
      (lt_of_le_of_ne t.2.2 (fun e=>bad.2 (Subtype.ext e))) h
  · rintro (rfl|rfl);exact a.source.symm ▸ ax;exact a.target.symm ▸ ay

private theorem exists_reference (r : ℕ) (N : ProperArcNeighborhoods) (surf : Ordinary (perimeter (2*r+1))) :
    Nonempty (Relative.EndCharts (perimeter (2*r+1))) := by
  let :=PerimeterArcs.page_t2 (2*r+1)
  have ax : south (2*r+1)∈perimeter (2*r+1) :=
    ((PerimeterArcs.sideEquiv _) ⟨south (2*r+1),south_mem (2*r+1)⟩).property
  have ay := ((PerimeterArcs.sideEquiv _) (OddAccess.q₂ r)).property
  obtain ⟨J,_⟩:=make N surf (OddAccess.beta r) ax ay
    (((OddAccess.beta r).continuous.isClosedEmbedding (OddAccess.injective r)).isEmbedding)
    (fun t x y=>OddAccess.interior_avoids r t ⟨x,y⟩)
  exact ⟨reference J⟩

private theorem from_readers (normal : NormalForms) (boundary : BoundaryTheorem) (ori : FundamentalClassTheorem)
    (circles : PageRegion.JordanBicollars) (N : ProperArcNeighborhoods)
    (reader : ∀ r b (v : Circle≃ₜCircle), signedDegree (((pageReader r).comp (model r b)).comp (v:C(_,_)))=signedDegree (v:C(_,_))) :
    Relative.OrientedRibbons := by
  intro r x y xy
  let :=PerimeterArcs.page_t2 (2*r+1)
  have pg : Ordinary (perimeter (2*r+1)):=by rw [←page_edge r];exact (page ori circles r).ordinary
  have pt (z : CircuitIndex.Color (2*r+1) × Clock) : point r z∈perimeter (2*r+1) :=
    ((PerimeterArcs.sideEquiv _ ) (VerticalAnnuli.boundary _ (by omega) z)).property
  by_cases ex : ∃ a : Path (point r x) (point r y), IsEmbedding a ∧ Proper a
  · obtain ⟨a,ea,pa⟩:=ex
    obtain ⟨J,j⟩:=make N pg a (pt x) (pt y) ea pa
    have dj : DistinctEnds J := ⟨x,y,xy,(j 0).trans a.source,(j 1).trans a.target⟩
    refine ⟨reference J,?_⟩
    intro u eu pu
    obtain ⟨K,k⟩:=make N pg u (pt x) (pt y) eu pu
    have dk : DistinctEnds K := ⟨x,y,xy,(k 0).trans u.source,(k 1).trans u.target⟩
    have df : DistinctEnds (Arc.flip K) := by
      refine ⟨x,y,xy,?_,?_⟩
      · exact (congrArg (fun s=>K.chart (0,s)) neg_zero).trans ((k 0).trans u.source)
      · exact (congrArg (fun s=>K.chart (1,s)) neg_zero).trans ((k 1).trans u.target)
    have c : Center J K := by
      intro b; apply Subtype.ext
      cases b
      · exact ((j 0).trans a.source).trans ((k 0).trans u.source).symm
      · exact ((j 1).trans a.target).trans ((k 1).trans u.target).symm
    obtain ⟨L,v,lk,cL,pos,along⟩:=choose normal boundary J K c (Atlas.distinct r J dj) (Atlas.distinct r K dk)
      (Atlas.ordinary ori circles r J dj).1 (Atlas.ordinary ori circles r K dk).1
      (Atlas.ordinary ori circles r _ df).1 (pageReader r) (reader r)
    exact ⟨L,fun t=>(lk t).trans (k t),positive J L v cL pos along⟩
  · exact ⟨(exists_reference r N pg).some,fun a ea pa=>(ex ⟨a,ea,pa⟩).elim⟩

/-- For each ordered pair of points on different polygon perimeter circles,
one pair of actual real-coordinate germs works for every proper embedded
spanning arc, with its given parametrization. -/
theorem oriented_ribbons (normal : NormalForms) (boundary : BoundaryTheorem) (ori : FundamentalClassTheorem)
    (circles : PageRegion.JordanBicollars) (N : ProperArcNeighborhoods) :
    Relative.OrientedRibbons :=
  from_readers normal boundary ori circles N (fun r b v=>pageReader_comp r b (v:C(Circle,Circle)))

end EmbeddedSurfaces.Geometry.PhaseIX.Bordered.FreeEnds
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.FreeEnds.oriented_ribbons
