import SignedCyclicCover
import MarkedAbelianization
import EmbeddedSurfaces.Algebra.PositiveAbelianization
import EmbeddedSurfaces.Geometry.RimDisjointMeridian

/-! Signed geometric covers from a marked presentation of the actual complement group. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.SurfaceGroupCover
open OAI.AlgebraicTopology.VanKampen TauCeti.HurewiczOne

variable {X : ClosedOriented 4} (F : SurfaceIn X) {x : OpenComplement F.parametrization}
    {G : Type} [Group G] (b : Alexander.Marking G)
    (e : Loops (OpenComplement F.parametrization) x ≃* G)

/-- Abelianization and degree-one Hurewicz determine the integral homology
of the complement before choosing any cyclic cover. -/
def baseHomology (gen : PositiveAbelianization.Generated b) :
    Homology 1 (OpenComplement F.parametrization) ≃ₗ[ℤ] ℤ := by
  let : PathConnectedSpace (OpenComplement F.parametrization) := Rim.surfaceComplement_pathConnected F
  let h := hurewiczHomologyAddEquiv (X := TopCat.of (OpenComplement F.parametrization)) x
  let k := (MulEquiv.inv' (FundamentalGroup _ x)).trans e
  exact (h.symm.trans (k.abelianizationCongr.trans (PositiveAbelianization.equiv gen)).toAdditive).toIntLinearEquiv

private def character : FundamentalGroup (OpenComplement F.parametrization) x →* Multiplicative ℤ :=
  let A := FundamentalGroup (OpenComplement F.parametrization) x
  (MulOpposite.opMulEquiv.symm.toMonoidHom.comp (b.character.comp e.toMonoidHom).op).comp (MulEquiv.opOp A).toMonoidHom

variable (gen : PositiveAbelianization.Generated b) (m : Path x x)
    (pos : IsPositiveMeridian F.parametrization F.surface.orientation X.orientation m.toContinuousMap)
    (mark : e (toLoop (.mk m)) = b.meridian)

/-- The positive chart supplies the lift which singles out the deck generator. -/
def cover : MeridianCover F.parametrization F.surface.orientation X.orientation :=
  MeridianCover.ofSurfaceCharacter F ⟨(baseHomology F b e gen).symm⟩ (character F b e) m pos
    ((congrArg b.character mark).trans b.positive)

private def castPoint {Y : Type} [TopologicalSpace Y] {y z : Y} (h : y=z) : Loops Y y ≃* Loops Y z := by
  cases h; exact MulEquiv.refl _

private theorem castPoint_loop {Y : Type} [TopologicalSpace Y] {y z : Y} (h : y=z) (m : Path z z) :
    castPoint h (toLoop (.mk (m.cast h h))) = toLoop (.mk m) := by cases h; rfl

/-- The homology of the realized cover, with its positive deck action, agrees
over the Laurent ring with the Alexander module of the marked presentation. -/
def coverModule :
    (cover F b e gen m pos mark).AlexanderModule ≃ₗ[LaurentPolynomial ℤ] Alexander.Carrier b := by
  let U : TopologicalSpace.Opens X.carrier := ⟨(Set.range F.parametrization)ᶜ,
    (isCompact_range F.embedded.isEmbedding.continuous).isClosed.isOpen_compl⟩
  let : ChartedSpace (Euclid 4) (OpenComplement F.parametrization) := inferInstanceAs (ChartedSpace (Euclid 4) U)
  let := ChartedSpace.locallyPathConnectedSpace (Euclid 4) (OpenComplement F.parametrization)
  let := SignedCyclicCover.manifold_semilocally 4 (OpenComplement F.parametrization)
  let := Rim.surfaceComplement_pathConnected F
  let R := cover F b e gen m pos mark
  have H (t : unitInterval) : R.meridianPath t = m t :=
    SignedCyclicCover.projection_lift (character F b e) m t
  have hb : R.basepoint = x := (H 0).trans m.source
  have hp : R.meridianPath = m.cast hb hb := Path.ext (funext H)
  let w := (castPoint hb).trans e
  have hm : w R.traversalMarking.meridian = b.meridian := by
    change e (castPoint hb (toLoop (.mk R.meridianPath))) = b.meridian
    rw [hp,castPoint_loop,mark]
  exact R.alexanderComparison.trans (R.moduleEquivOfMeridianIso b w (hm ▸ IsConj.refl _))

/-- Move a presentation to the basepoint of a geometric chart loop.
A path from the presentation point to the chart point gives conjugation
in traversal order along the path, loop and reversed path. -/
def rebase {Y : Type} [TopologicalSpace Y] {u v : Y} (q : Path u v) :
    Loops Y v ≃* Loops Y u :=
  { toFun := Rim.DisjointMeridian.atStart q
    invFun := Rim.DisjointMeridian.atStart q.symm
    map_mul' := by intro a c; apply toPathClass_injective; simp [Rim.DisjointMeridian.atStart,Path.Homotopic.Quotient.trans_assoc]
    left_inv := by intro a; apply toPathClass_injective; simp [Rim.DisjointMeridian.atStart,Path.Homotopic.Quotient.trans_assoc]
    right_inv := by intro a; apply toPathClass_injective; simp [Rim.DisjointMeridian.atStart,Path.Homotopic.Quotient.trans_assoc] }

/-- A positive chart can be based anywhere. Its class, after transport,
need only be conjugate to the marked positive generator. -/
def realizeAt {y : OpenComplement F.parametrization} (q : Path x y) (m : Path y y)
    (pos : IsPositiveMeridian F.parametrization F.surface.orientation X.orientation m.toContinuousMap)
    (hc : IsConj (e (rebase q (toLoop (.mk m)))) b.meridian) :
    (P : MeridianCover F.parametrization F.surface.orientation X.orientation) ×
      (P.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] Alexander.Carrier b) := by
  let k := (isConj_iff.mp hc).choose
  let f := ((rebase q).trans e).trans (MulAut.conj k)
  have h : f (toLoop (.mk m)) = b.meridian := (isConj_iff.mp hc).choose_spec
  exact ⟨cover F b f gen m pos h,coverModule F b f gen m pos h⟩

end EmbeddedSurfaces.Geometry.SurfaceGroupCover
