import RimHomology
import EmbeddedSurfaces.Geometry.RimTubeTwist

/-! The monodromy character of a geometric meridional cover is the positive
abelianization map. This fixes the sign in every based group coordinate system. -/
noncomputable section
open TauCeti.HurewiczOne
namespace EmbeddedSurfaces.Geometry.MeridianCover

variable {k : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
  {f : Y → X} {oY : Orientation k Y} {oX : Orientation (k+2) X}
  (P : MeridianCover f oY oX) {H : Type} [Group H] (e : P.TraversalGroup ≃* H)

private abbrev Z := Multiplicative ℤ

/-- Hurewicz and the homology of the base give an integral cyclic group before a sign is chosen. -/
private def cyclicAbelianization : Group.Abelianization H ≃* Z := by
  let : PathConnectedSpace (OpenComplement f) := P.onto.pathConnectedSpace P.covering.continuous
  let u := e.symm.trans (MulEquiv.inv' (FundamentalGroup (OpenComplement f) P.basepoint)).symm
  let v := hurewiczHomologyAddEquiv (X := TopCat.of (OpenComplement f)) P.basepoint
  exact u.abelianizationCongr.trans ((v.trans P.baseH1.some.toAddEquiv.symm).toMultiplicativeRight)

private theorem cyclicEnd_injective (g : Z →* Z) (s : Function.Surjective g) : Function.Injective g := by
  let F : ℤ →+ ℤ := g.toAdditive
  have mult (n : ℤ) : F n = n * F 1 := by
    simpa only [zsmul_eq_mul,Int.cast_id,mul_one] using F.map_zsmul n 1
  have nz : F 1 ≠ 0 := by
    intro h
    obtain ⟨x,hx⟩ := s (.ofAdd 1)
    have hx' : F x.toAdd = 1 := congrArg Multiplicative.toAdd hx
    rw [mult,h,mul_zero] at hx'
    contradiction
  intro x y eqn
  have he : F x.toAdd = F y.toAdd := congrArg Multiplicative.toAdd eqn
  rw [mult x.toAdd,mult y.toAdd] at he
  exact Multiplicative.toAdd.injective (mul_right_cancel₀ nz he)

private theorem character_on_abelianization_bijective :
    Function.Bijective (Group.Abelianization.lift (P.inCoordinates e)) := by
  let q := Group.Abelianization.lift (P.inCoordinates e)
  have onto : Function.Surjective q := by
    intro n
    refine ⟨Group.Abelianization.of (e (Alexander.powers P.traversalMarking n)),?_⟩
    change P.traversalMarking.character (e.symm (e (Alexander.powers P.traversalMarking n))) = n
    rw [e.symm_apply_apply,Alexander.character_powers]
  let E := P.cyclicAbelianization e
  have hi := cyclicEnd_injective (q.comp E.symm.toMonoidHom) (onto.comp E.symm.surjective)
  exact ⟨fun x y h => E.injective (hi (by simpa [MonoidHom.comp_apply] using h)),onto⟩

/-- Abelianization of the actual based complement group. The forward function is the
map induced by the specified cover's monodromy, with no ambiguity of sign. -/
def markedAbelianization : Group.Abelianization H ≃* Multiplicative ℤ :=
  MulEquiv.ofBijective (Group.Abelianization.lift (P.inCoordinates e))
    (P.character_on_abelianization_bijective e)

@[simp] theorem markedAbelianization_of (x : H) :
    P.markedAbelianization e (Group.Abelianization.of x) = P.inCoordinates e x := by
  change Group.Abelianization.lift (P.inCoordinates e) (Group.Abelianization.of x) = _
  exact Group.Abelianization.lift_apply_of (P.inCoordinates e) x

/-- A based loop has zero signed winding if and only if it belongs to the commutator subgroup. -/
theorem coordinateCharacter_zero_iff (x : H) :
    P.inCoordinates e x = 1 ↔ x ∈ commutator H := by
  rw [← Group.Abelianization.ker_of]
  change P.inCoordinates e x = 1 ↔ Group.Abelianization.of x = 1
  rw [← P.markedAbelianization_of e, ← (P.markedAbelianization e).map_one]
  exact (P.markedAbelianization e).injective.eq_iff

theorem coordinateCharacter_ker : (P.inCoordinates e).ker = commutator H :=
  Subgroup.ext (P.coordinateCharacter_zero_iff e)

/-- The equivalence required by the knot-side retraction sends any coordinate positive meridian to +1. -/
theorem markedAbelianization_positive (m : H) (hm : P.inCoordinates e m = Multiplicative.ofAdd 1) :
    P.markedAbelianization e (Group.Abelianization.of m) = Multiplicative.ofAdd 1 :=
  (P.markedAbelianization_of e m).trans hm

end EmbeddedSurfaces.Geometry.MeridianCover

namespace EmbeddedSurfaces.Geometry.Rim.FramedTube
open OAI.AlgebraicTopology.VanKampen RimIncidence
variable {arc : LongArc} {s : Cutoff arc} (T : FramedTube s)
  {K : ClassicalKnot} {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
  (Q : MeridianCover K.val o₁ o₃)
  (e : Q.TraversalGroup ≃* Loops (Cutoff.SliceExterior arc) (endCircle s 1))

/-- For a geometric knot cover, the normalized smooth framing has longitude in the
derived subgroup at the actual end-circle basepoint. -/
theorem normalizedLongitude_mem_commutator
    (hm : Q.inCoordinates e (meridian (endCircle s) 1) = Multiplicative.ofAdd 1) :
    (T.normalizedTube (Q.inCoordinates e)).constantLongitude 1 ∈
      commutator (Loops (Cutoff.SliceExterior arc) (endCircle s 1)) :=
  (Q.coordinateCharacter_zero_iff e _).mp (T.normalized_longitude _ hm)

/-- Geometric coordinates at the end circle, using a specified homeomorphism
of the long arc complement with the classical knot complement. -/
def endBaseChange (s : Cutoff arc) (Q : MeridianCover K.val o₁ o₃)
    (j : OpenComplement arc.arc ≃ₜ OpenComplement K.val) :
    Q.TraversalGroup ≃* Loops (Cutoff.SliceExterior arc) (endCircle s 1) :=
  (Q.atPoint (j (endCircle s 1))).trans (loopEquiv j.toHomotopyEquiv (endCircle s 1)).symm

/-- A presented classical knot gives the required coordinates by stereographic
projection. Only the evaluation on the geometric positive normal circle is needed. -/
theorem presentedLongitude_mem_commutator (p : StandardSphere 1)
    (L : Euclid 1 ≃L[ℝ] ℝ) (J : Euclid 3 ≃L[ℝ] Slice)
    (he : Set.range arc.arc = Set.range (puncturedKnot K p L J))
    (hm : Q.inCoordinates (endBaseChange s Q (presentedComplement arc K p L J he))
      (meridian (endCircle s) 1) = Multiplicative.ofAdd 1) :
    (T.normalizedTube (Q.inCoordinates (endBaseChange s Q (presentedComplement arc K p L J he)))).constantLongitude 1
      ∈ commutator (Loops (Cutoff.SliceExterior arc) (endCircle s 1)) :=
  T.normalizedLongitude_mem_commutator Q _ hm

end EmbeddedSurfaces.Geometry.Rim.FramedTube

#print axioms EmbeddedSurfaces.Geometry.MeridianCover.markedAbelianization
#print axioms EmbeddedSurfaces.Geometry.MeridianCover.markedAbelianization_of
#print axioms EmbeddedSurfaces.Geometry.MeridianCover.coordinateCharacter_ker
#print axioms EmbeddedSurfaces.Geometry.MeridianCover.markedAbelianization_positive
#print axioms EmbeddedSurfaces.Geometry.Rim.FramedTube.normalizedLongitude_mem_commutator

#print axioms EmbeddedSurfaces.Geometry.Rim.FramedTube.presentedLongitude_mem_commutator
