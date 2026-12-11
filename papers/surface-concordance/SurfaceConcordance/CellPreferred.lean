import SurfaceConcordance.CellAmbient

/-! The canonical range comparison at the requested fundamental group.
Changing a pointed presentation uses only its basepoint equality. -/
noncomputable section
namespace SurfaceConcordance.Interior
open Topology Set Geometric CategoryTheory
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {W S : Type*} [TopologicalSpace W] [TopologicalSpace S] {U : Set W}
  [T2Space W] [ChartedSpace (Euc 4) U] [IsManifold (𝓡 4) ∞ U]
  [SecondCountableTopology U] [ConnectedSpace U] (o : OrientedAtlas 4 U)
  {w : W} (hw : w ∈ U) {H : Subgroup (FundamentalGroup W w)}

theorem map_range (he : IsEquivalence (incl U)) (C : SubgroupCover w H) :
    (mH o he (show C.projection C.point ∈ U by rw [C.over]; exact hw)
      (pointedSubgroup C.projection C.point)).range.map C.vectorEquiv.toAddMonoidHom =
      (mH o he hw H).range := by
  rcases C with @⟨E,top,pc,p,hp,y,hy,im⟩
  subst w
  have e : FundamentalGroup.mapOfEq p (rfl : p y = p y) = FundamentalGroup.map p y := by
    ext a
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  simp only [SubgroupCover.vectorEquiv]
  have him : pointedSubgroup p y = H := (congrArg MonoidHom.range e).symm.trans im
  cases him
  change (mH o he hw (pointedSubgroup p y)).range.map (AddMonoidHom.id _) = _
  exact AddSubgroup.map_id _

variable {f : C(S,U)} (D : Push U (range ((incl U).comp f)))
  [T2Space S] [CompactSpace S] [SecondCountableTopology S] [ChartedSpace (Euc 2) S]
  [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
  (ef : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
  {v : S} {b : Path w (f v).val} (C : SubgroupCover w (surfaceImage ((incl U).comp f) v b))

def theta : Additive (FundamentalGroup C(S,C.Total) (C.preferred ((incl U).comp f) v b)) →+
    ObstructionVector (surfaceImage ((incl U).comp f) v b) :=
  C.vectorEquiv.toAddMonoidHom.comp
    (ambientTheta D C.projection C.covering C.point (C.over.symm ▸ hw)
      (C.preferred ((incl U).comp f) v b) (C.preferred_spec ((incl U).comp f) v b).2.1 ef)

theorem preferred_localization {g : ℕ} (hg : 1 ≤ g) (genus : HasSurfaceGenus v g)
    (pi : Function.Injective (surfaceHom ((incl U).comp f) v b))
    (coh : H1Vanishing ((piTwoRep W w).comp (surfaceHom ((incl U).comp f) v b))) :
    (theta hw D ef C).range = (mH o D.equivalence hw (surfaceImage ((incl U).comp f) v b)).range := by
  let a := (incl U).comp f
  let F := C.preferred a v b
  have h := C.preferred_spec a v b
  have inj : Function.Injective (FundamentalGroup.map a v) := by
    intro r s e
    apply pi
    change surfaceHom a v b r = surfaceHom a v b s
    simp only [surfaceHom,MonoidHom.coe_mk,OneHom.coe_mk,e]
  have bij := (preferredLiftFundamentalEquiv C.projection C.covering C.point a v (C.access a v b)
    (C.image_at_mark a v b) F h.1 h.2.1 inj).bijective
  have loc := localization D C.projection C.covering C.point (C.over.symm ▸ hw)
    F h.2.1 o ef hg genus bij (cohomology_interior _ D.equivalence f v b coh)
  rw [← map_range o hw D.equivalence C,← loc]
  ext r
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,⟨k,rfl⟩,rfl⟩
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k,rfl⟩

end SurfaceConcordance.Interior
