import MarkedAbelianization
import EmbeddedSurfaces.Paper.ExteriorRetraction

/-! The smooth character-zero longitude dies under the retraction of the
actual new complement. The end basepoint is carried to the attaching torus
along the axial sweep, and one signed knot-meridian evaluation suffices. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Rim.Cutoff
open RimIncidence OAI.AlgebraicTopology.VanKampen CategoryTheory
variable {X : ClosedOriented 4} {F : SurfaceIn X} (c : Coordinates F) {k : LongArc} (s : Cutoff k)
local instance : PathConnectedSpace (c.outside k s.radius) := outsideConnected c s
local instance : PathConnectedSpace (SliceExterior k) := k.complement_pathConnected

private def endSweep : s.normalCircle.Homotopy (FramedTube.endCircle s) :=
  (ContinuousMap.Homotopy.refl s.shellInclusion).comp (s.sweepShell 0 s.d)

/-- Transport from the gluing basepoint to the framed longitude's endpoint. -/
def transportToEnd : Loops (SliceExterior k) (s.normalCircle 1) ≃*
    Loops (SliceExterior k) (FramedTube.endCircle s 1) :=
  ((asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso (endSweep s))).app (FundamentalGroupoid.mk 1)).conj.op

theorem transport_meridian : transportToEnd s (meridian s.normalCircle 1) = meridian (FramedTube.endCircle s) 1 := by
  let E := (asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso (endSweep s))).app (FundamentalGroupoid.mk 1)
  let a := toPathClass ((winding (1:Circle)).symm (Multiplicative.ofAdd (1:ℤ)))
  apply MulOpposite.unop_injective
  apply End.ext
  change E.inv ≫ (FundamentalGroupoid.map s.normalCircle).map a ≫ E.hom =
    (FundamentalGroupoid.map (FramedTube.endCircle s)).map a
  rw [Iso.inv_comp_eq]
  exact (FundamentalGroupoidFunctor.homotopicMapsNatIso (endSweep s)).naturality a

variable {K : ClassicalKnot} {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
  (Q : MeridianCover K.val o₁ o₃) (j : OpenComplement k.arc ≃ₜ OpenComplement K.val)
  (hk : Q.inCoordinates (sliceBaseChange s Q j) (meridian s.normalCircle 1) = Multiplicative.ofAdd 1)

def coverRetraction := exteriorRetraction c s
  (Q.markedAbelianization (sliceBaseChange s Q j)) (Q.markedAbelianization_positive _ _ hk)

def endCoordinates := (sliceBaseChange s Q j).trans (transportToEnd s)

/-- The new exterior loop obtained by inclusion of the normalized smooth
longitude after transport back along the axial sweep. -/
def includedLongitude (T : FramedTube s) :=
  fromKnot c s ((transportToEnd s).symm ((T.normalizedTube (Q.inCoordinates (endCoordinates s Q j))).constantLongitude 1))

theorem kills_normalized_longitude (T : FramedTube s) :
    coverRetraction c s Q j hk (includedLongitude c s Q j T) = 1 := by
  let e := endCoordinates s Q j
  have pos : Q.inCoordinates e (meridian (FramedTube.endCircle s) 1) = .ofAdd 1 := by
    rw [← transport_meridian]
    change Q.traversalMarking.character ((sliceBaseChange s Q j).symm ((transportToEnd s).symm
      (transportToEnd s (meridian s.normalCircle 1)))) = _
    rw [MulEquiv.symm_apply_apply]
    exact hk
  have h := T.normalizedLongitude_mem_commutator Q e pos
  apply retract_derived_knot
  rw [← map_commutator_of_surjective (f := (transportToEnd s).symm.toMonoidHom) (transportToEnd s).symm.surjective]
  exact ⟨_,h,rfl⟩

end EmbeddedSurfaces.Geometry.Rim.Cutoff
