import IXPositiveStrip
import IXSurfaceSlitOrdinary

/-! Application to the actual connecting arc. A topological regular
neighborhood of each unparametrized proper arc suffices; no boundary germ,
side label, common ribbon, or mapping-class orbit is prescribed. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
namespace EmbeddedSurfaces.Geometry.PhaseIX.Bordered
open Rim Rim.History ArcMarked Seed Seed.ProductMarking Seed.PageBoundary
open SurfaceBanks SurfaceSlit PhaseVIII
open private Relative.endTime from VIIIRelativeSurface
open private SurfaceBanks.component SurfaceBanks.angle SurfaceBanks.negative SurfaceBanks.positive from VIIIBoundaryClassification

/-- Relative regular neighborhood of an unparametrized proper Jordan arc in a
compact orientable bordered surface. Width and orientation are free. -/
def ProperArcNeighborhoods : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (D : Set X), Ordinary D →
    ∀ (a : C(I,X)), IsEmbedding a → (∀ t,a t∈D ↔ t=0 ∨ t=1) →
    ∃ J : Ribbon D,range (fun t : I=>J.chart (t,0))=range a

theorem parametrize {X : Type} [TopologicalSpace X] {D : Set X}
    (N : ProperArcNeighborhoods) (surf : Ordinary D) (a : C(I,X)) (ea : IsEmbedding a)
    (proper : ∀ t,a t∈D ↔ t=0 ∨ t=1) :
    ∃ J : Ribbon D, ∀ t : I,J.chart (t,0)=a t := by
  obtain ⟨K,im⟩:=N X D surf a ea proper
  let c : C(I,X) := ⟨fun t=>K.chart (t,0),K.chart.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have ec : IsEmbedding c := K.embed.isEmbedding.comp (isEmbedding_prodMkLeft (0:ℝ))
  let f: I≃ₜI := (ea.toHomeomorph.trans (Homeomorph.setCongr im.symm)).trans ec.toHomeomorph.symm
  have eqn (t : I) : K.chart (f t,0)=a t :=
    congrArg Subtype.val (ec.toHomeomorph.apply_symm_apply ⟨a t,im.symm ▸ mem_range_self t⟩)
  let u:=f.prodCongr (Homeomorph.refl ℝ)
  refine ⟨⟨K.chart.comp (u:C(I×ℝ,I×ℝ)),K.embed.comp u.isOpenEmbedding,?_⟩,eqn⟩
  intro t s
  change K.chart (f t,s)∈D ↔ _
  exact (K.ends (f t) s).trans (((K.ends (f t) 0).symm.trans ((eqn t) ▸ proper t)))

private theorem bank_perim (r : ℕ) (b : Bool) (z : Circle) : model r b z∈perimeter (2*r+1) :=
  (Reflection.bankParam_val r b z) ▸ (Reflection.bankParam r (b,z)).property

private theorem marked_ends {r : ℕ} (J : Arc.Strip r) (h : Arc.Anchored J) : DistinctEnds J := by
  refine ⟨(SurfaceBanks.component r false,SurfaceBanks.angle r false 1),
    (SurfaceBanks.component r true,SurfaceBanks.angle r true 1),?_,h false,h true⟩
  intro e; have v:=congrArg Fin.val e; change 1=0 at v; omega

theorem actual {g : ℕ} (hg : 0<g) (trans : SurfaceGenerators.ImageTransitive (closedSurface g hg))
    (N : NormalForms) (B : BoundaryTheorem) (neighborhood : ProperArcNeighborhoods)
    (ori : FundamentalClassTheorem) (collars : PageRegion.JordanBicollars) :
    CompactArcClassification (closedSurface g hg) := by
  intro A conn a ea proper
  obtain ⟨r,e,along,perim,Q,test⟩:=banks hg trans (classify_two N) (extend_two B) ori collars A conn
  let p:=model r
  let D:=perimeter (2*r+1)
  let old:=CutSurface.model_page r
  let :=old.2.1
  have Dsurf : Ordinary D := by
    change Ordinary (perimeter (2*r+1))
    rw [←page_edge r]; exact (page ori collars r).ordinary
  have hx : p false 1=(OddAccess.q₂ r).val :=
    (congrArg (p false) Cutoff.turn.source.symm).trans ((SurfaceBanks.negative r 0).trans (OddBoundaryWord.lap r).source)
  have hy : p true 1=south (2*r+1) :=
    (congrArg (p true) Cutoff.turn.source.symm).trans ((SurfaceBanks.positive r 0).trans (mainLap r).source)
  let α : Path (p false 1) (p true 1) := (a.map e.continuous).cast (along false 1).symm (along true 1).symm
  let β : Path (p false 1) (p true 1) := (OddAccess.beta r).symm.cast hx hy
  have eb : IsEmbedding β :=
    (((OddAccess.beta r).continuous.isClosedEmbedding (OddAccess.injective r)).isEmbedding).comp unitInterval.symmHomeomorph.isEmbedding
  have make (s : Path (p false 1) (p true 1)) (es : IsEmbedding s) (inside : ∀t : I,0<(t:ℝ) → (t:ℝ)<1 → s t∉D) :
      ∃ J : Arc.Strip r, (∀ t : I,J.chart (t,0)=s t) ∧ Arc.Anchored J := by
    have boundary (t : I) : s t∈D ↔ t=0 ∨ t=1 := by
      constructor
      · intro ht
        by_contra! bad
        exact inside t (lt_of_le_of_ne t.2.1 (fun z=>bad.1 (Subtype.ext z.symm)))
          (lt_of_le_of_ne t.2.2 (fun z=>bad.2 (Subtype.ext z))) ht
      · rintro (rfl|rfl)
        · exact s.source.symm ▸ bank_perim r false 1
        · exact s.target.symm ▸ bank_perim r true 1
    obtain ⟨J,hJ⟩:=parametrize neighborhood Dsurf s.toContinuousMap es boundary
    exact ⟨J,hJ,fun b=>by cases b; exact (hJ 0).trans s.source; exact (hJ 1).trans s.target⟩
  obtain ⟨J,j,hj⟩:=make α (e.isEmbedding.comp ea) (fun t t₀ t₁ h=>proper t t₀ t₁ ((perim (a t)).mp h))
  obtain ⟨K,k,hk⟩:=make β eb (by
    intro t t₀ t₁; apply OddAccess.interior_avoids r (unitInterval.symm t)
    change 0<1-(t:ℝ) ∧ 1-(t:ℝ)<1; constructor <;> linarith)
  obtain ⟨h,v,arc,onBanks,based,degree⟩:=Arc.positive N B hj hk
    (fun L m=>(Atlas.ordinary ori collars r L (marked_ends L m)).1) Q test
  let F:=e.trans h
  have compare (b : Bool) (q : Path (p b 1) (p b 1)) (lap : ∀t,p b (Cutoff.turn t)=q t) :
      SameTraversal ((compactLap A b).map F.continuous) q := by
    obtain ⟨time,t₀,t₁,value⟩:=BoundaryTraversal.same_traversal (v b) (based b) (degree b)
    refine ⟨time,t₀,t₁,?_⟩; intro t
    change h (e (bankCircle A.cylinder A.cylinder_open A.cutoff.d b (Cutoff.turn t)))=_
    rw [along,onBanks]
    exact (congrArg (p b) (value t)).trans (lap _)
  let q₀ := (OddBoundaryWord.lap r).cast hx hx
  let q₁ := (mainLap r).cast hy hy
  refine ⟨r,⟨⟨F,?_,?_,?_⟩⟩⟩
  · obtain ⟨m,h₀,h₁,ht⟩:=compare false q₀ (SurfaceBanks.negative r)
    exact ⟨m,h₀,h₁,ht⟩
  · obtain ⟨m,h₀,h₁,ht⟩:=compare true q₁ (SurfaceBanks.positive r)
    exact ⟨m,h₀,h₁,ht⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨unitInterval.symm t,(k t).symm.trans ((arc t).symm.trans (congrArg h (j t)))⟩

end EmbeddedSurfaces.Geometry.PhaseIX.Bordered
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.parametrize
#print axioms EmbeddedSurfaces.Geometry.PhaseIX.Bordered.actual
