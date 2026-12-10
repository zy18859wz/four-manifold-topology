import ActualFillingHistory
import EmbeddedSurfaces.Surface.FillCoreEligible
import EmbeddedSurfaces.Geometry.RimAdaptedCrossing
/-! The geometric HNN computation at each indexed step of the actual
ordered initial filling chain. Bank-to-bank paths are geometric inputs to
the adapted equation, whereas connectedness and essentiality are proved here. -/
noncomputable section
open Set Function Topology ContinuousMap Manifold OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace EmbeddedSurfaces.Geometry.Rim.History
open RimIncidence Cutoff NormalUpdate RoofStep Amalgam
variable {S : ClosedOriented 2} {X : ClosedOriented 4}

/-- The true marked HNN computation for the next site in a physical history.
Both eligibility facts are included in the conclusion. -/
def HasAdaptedStep (B : Embedded S X) (l : List (Site S)) (A : Site S) : Prop :=
  ∃ (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
    (essential : Injective (onLoops (AnnularCut.core A.cylinder) 1)),
    let B₀ := B.perform l
    let c := B₀.block A
    let s := A.cutoff
    let h := B₀.aligned A
    let emb := AnnularCutTraversal.embedding c
    let wide := AnnularCut.thick_connected A.cylinder emb s.d s.hd.le conn
    let P := AnnularCutTraversal.diagram c s wide
    let q := P.basepoint
    let L := oldEdge c s
    let K := RimSurgery.knotEdge (meridian s.normalCircle 1)
    ∃ (lead : Path q (entry c s 1)) (hq : q∈access c s),
      ∀ (x : P.E () false) (y : P.E () true)
        (a : Path q x.val) (m : Path x.val y.val) (b : Path y.val q),
        (∀ t,a t∈(AnnularCut.removed A.cylinder s.d)ᶜ) → (∀ t,m t∈range A.cylinder) →
        (∀ t,b t∈(AnnularCut.removed A.cylinder s.d)ᶜ) →
        AdaptedAnnulus A.cylinder emb s.d s.hd.le wide essential
          ((left L K).comp ((oldMark c s B₀.tube h 1 lead).symm.toMonoidHom.comp (B₀.push q)))
          ((normalMark c s B₀.tube A.framed h 1 lead hq).toMonoidHom.comp ((B₀.next A).push q))
          (right L K (Seed.BasedDiskGroup.toCenter s (A.framed.constantLongitude 1),1))⁻¹
          (toLoop (.mk ((a.trans m).trans b)))

end EmbeddedSurfaces.Geometry.Rim.History
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
open Rim RimIncidence History

/-- The complete initial filling chain is constructed on a single seed.
Every prefix is faithful and normalized, and every named next site has
the marked geometric HNN update on all bank-to-bank crossing paths. -/
theorem geometric_chain {J : ClassicalKnot} (P : FramedPresentation J)
    (inc : OrientedCap.IncompressiblePeriphery J) (g : ℕ) (hg : 2≤g)
    (knots : Fin (2*g) → LongArc) (s : ∀ i, Cutoff (knots i)) (T : ∀ i, FramedTube (s i))
    (U : Fin (2*g) → Set (surface g)) (op : ∀ i, IsOpen (U i)) (inside : ∀ i, range (curve i)⊆U i) :
    ∃ (Z : Embedded (closedSurface g (by omega)) (roundSphere 4 (by decide) fourSphereOrientation))
      (q : surface g) (D : ChainCharts g) (full : ∀ i,(D i).target=univ),
      let A := fun i => (show FramedSite (closedSurface g (by omega)) from ⟨D i,full i,knots i,s i,T i⟩).site
      let l := List.ofFn A
      (∀ i, (D i).source⊆U i ∧ (D i).symm (1,0)=curve i 1 ∧ range (fun z : Circle => (D i).symm (z,0))=range (curve i)) ∧
      (∀ n : ℕ, let E := Z.perform (l.take n)
        Injective (E.push q) ∧ E.NormalizedAt q ∧ (integralHomology 1).map (TopCat.ofHom E.section)=0) ∧
      ∀ i : Fin (2*g), HasAdaptedStep Z (l.take i.val) (A i) := by
  obtain ⟨Z,q,D,full,trace,all⟩ := actual_history hg knots s T P inc U op inside
  refine ⟨Z,q,D,full,trace,all,fun i => ?_⟩
  let A := fun j => (show FramedSite (closedSurface g (by omega)) from ⟨D j,full j,knots j,s j,T j⟩).site
  let l := (List.ofFn A).take i.val
  have emb : IsOpenEmbedding (A i).cylinder :=
    (D i).symm.toOpenPartialHomeomorph.isOpenEmbedding (full i)
  obtain ⟨conn,inj⟩ := core_eligible i (A i).cylinder emb (trace i).2.2
  exact ⟨conn,inj,Z.adapted_hnn l (A i) conn inj⟩

end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Rim.History.HasAdaptedStep
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.geometric_chain
