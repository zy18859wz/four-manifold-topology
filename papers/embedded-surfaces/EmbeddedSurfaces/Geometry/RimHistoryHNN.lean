import EmbeddedSurfaces.Geometry.RimGeometricHNN
import EmbeddedSurfaces.Geometry.RimSurgeryHistory

/-! The HNN formula at every prefix of a smooth surgery history.
Only the intrinsic next site must have connected complement and essential core. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
namespace EmbeddedSurfaces.Geometry.Rim.History
open RimIncidence Cutoff NormalUpdate RoofStep Amalgam

variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X)

/-- The chart on the parameter surface depends only on the site. -/
def Site.cylinder (A : Site S) : C(Annulus,S.carrier) :=
  ⟨A.annulus.symm,continuousOn_univ.mp (A.full ▸ A.annulus.contMDiffOn_invFun.continuousOn)⟩

theorem Embedded.perform_append_site (l : List (Site S)) (A : Site S) :
    B.perform (l++[A])=(B.perform l).next A := by
  induction l generalizing B with
  | nil => rfl
  | cons h l ih => exact ih (B.next h)

/-- After every finite prefix, the actual next normal section is the HNN
insertion into the former section, both viewed in the marked exterior pushout.
The base is in the negative bank and the multiplier on the right of the
old letter is the inverse zero-character longitude of the site's framing. -/
theorem Embedded.history_hnn (l : List (Site S)) (A : Site S)
    (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
    (essential : Injective (onLoops (AnnularCut.core A.cylinder) 1)) :
    let B₀ := B.perform l
    let c := B₀.block A
    let s := A.cutoff
    let h := B₀.aligned A
    let emb := AnnularCutTraversal.embedding c
    let wide := AnnularCut.thick_connected A.cylinder emb s.d s.hd.le conn
    let q := (AnnularCutTraversal.diagram c s wide).basepoint
    let L := oldEdge c s
    let K := RimSurgery.knotEdge (meridian s.normalCircle 1)
    B.perform (l++[A])=B₀.next A ∧
    ∃ (lead : Path q (entry c s 1)) (hq : q∈access c s),
      AnnularInsertion A.cylinder emb s.d s.hd.le wide essential
        ((left L K).comp ((oldMark c s B₀.tube h 1 lead).symm.toMonoidHom.comp (B₀.push q)))
        ((normalMark c s B₀.tube A.framed h 1 lead hq).toMonoidHom.comp ((B₀.next A).push q))
        (right L K (Seed.BasedDiskGroup.toCenter s (A.framed.constantLongitude 1),1))⁻¹ := by
  exact ⟨B.perform_append_site l A,section_hnn ((B.perform l).block A) A.cutoff
    (B.perform l).tube A.framed ((B.perform l).aligned A) conn essential⟩

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Site.cylinder
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.perform_append_site
#print axioms EmbeddedSurfaces.Geometry.Rim.History.Embedded.history_hnn
