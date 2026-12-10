import EmbeddedSurfaces.Geometry.Traversal
import EmbeddedSurfaces.Paper.OneSurgeryAlexander
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.HomologyLift

/-! The Alexander module of the actual positive meridional cover is isomorphic,
over the integral Laurent polynomial ring, to the abelianized character kernel
for the complement group in traversal order. -/

noncomputable section

open CategoryTheory TauCeti.HurewiczOne EmbeddedSurfaces

namespace EmbeddedSurfaces.Geometry.MeridianCover

variable {k : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
  {f : Y → X} {oY : Orientation k Y} {oX : Orientation (k+2) X}
  (P : MeridianCover f oY oX)

private abbrev loopClassEquiv :
    Additive (Group.Abelianization (FundamentalGroup P.total (P.lift 0))) ≃+ Homology 1 P.total :=
  hurewiczHomologyAddEquiv (X := TopCat.of P.total) (P.lift 0)

private abbrev abKernelEquiv :
    Additive (Group.Abelianization (FundamentalGroup P.total (P.lift 0))) ≃+
      Alexander.Carrier P.traversalMarking :=
  (P.fundamentalGroupEquivKernel.trans P.traversalKernelEquiv).abelianizationCongr.toAdditive

/-- Deck translation on homology agrees with the translated loop rebased along
the reverse of the lifted meridian. -/
theorem deckAction_hurewicz (g : FundamentalGroup P.total (P.lift 0)) :
    P.deckAction (P.loopClassEquiv (Additive.ofMul (Group.Abelianization.of g))) =
      P.loopClassEquiv (Additive.ofMul (Group.Abelianization.of (P.basedDeck g))) := by
  let T := TopCat.ofHom (P.generator.val : C(P.total, P.total))
  exact (homologyMap_hurewiczHomologyAddEquiv T
    (Additive.ofMul (Group.Abelianization.of g))).trans
    (hurewiczHomologyAddEquiv_fundamentalGroupMulEquivOfPath (X := TopCat.of P.total)
      P.liftToGenerator.symm (FundamentalGroup.map T.hom (P.lift 0) g)).symm

/-- The Laurent-linear comparison. Negation on abelianization cancels the
inversion in the multiplicative equivalence with the opposite group. -/
def alexanderComparison :
    P.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] Alexander.Carrier P.traversalMarking := by
  let E := P.loopClassEquiv.symm.trans (P.abKernelEquiv.trans (AddEquiv.neg _))
  apply LaurentAction.linearEquivOfIntertwines P.deckAction
    (Alexander.conjugation P.traversalMarking P.traversalMarking.meridian) E
  intro a
  obtain ⟨b, rfl⟩ := P.loopClassEquiv.surjective a
  obtain ⟨g, rfl⟩ := Group.Abelianization.surjective_of
    (G := FundamentalGroup P.total (P.lift 0)) (Additive.toMul b)
  change E (P.deckAction (P.loopClassEquiv (Additive.ofMul (Group.Abelianization.of g)))) =
    Alexander.conjugation P.traversalMarking P.traversalMarking.meridian
      (E (P.loopClassEquiv (Additive.ofMul (Group.Abelianization.of g))))
  rw [P.deckAction_hurewicz g]
  simp only [E, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, AddEquiv.neg_apply, map_neg]
  apply congrArg Neg.neg
  change Group.Abelianization.of
      (P.traversalKernelEquiv (P.fundamentalGroupEquivKernel (P.basedDeck g))) =
    Group.Abelianization.of (MulAut.conjNormal P.traversalMarking.meridian
      (P.traversalKernelEquiv (P.fundamentalGroupEquivKernel g)))
  exact congrArg Group.Abelianization.of (P.traversal_basedDeck g)

/-- Project a lifted loop and keep its direction in the traversal-order kernel. -/
def projectedLoop (g : FundamentalGroup P.total (P.lift 0)) :
    P.traversalMarking.character.ker :=
  ⟨MulOpposite.op (P.fundamentalGroupEquivKernel g).val, (P.fundamentalGroupEquivKernel g).property⟩

/-- On the homology class of each loop the comparison takes its projection
with its original direction. -/
theorem alexanderComparison_hurewicz (g : FundamentalGroup P.total (P.lift 0)) :
    P.alexanderComparison (hurewiczHomologyAddEquiv (X := TopCat.of P.total) (P.lift 0)
      (Additive.ofMul (Group.Abelianization.of g))) =
      Alexander.ofKernel P.traversalMarking (P.projectedLoop g) := by
  change -P.abKernelEquiv (P.loopClassEquiv.symm (P.loopClassEquiv
    (Additive.ofMul (Group.Abelianization.of g)))) = _
  rw [P.loopClassEquiv.symm_apply_apply]
  change -Additive.ofMul (Group.Abelianization.of
    (P.traversalKernelEquiv (P.fundamentalGroupEquivKernel g))) =
      Additive.ofMul (Group.Abelianization.of (P.projectedLoop g))
  rw [← ofMul_inv, ← map_inv]
  apply congrArg (fun x => Additive.ofMul (Group.Abelianization.of x))
  apply Subtype.ext
  apply MulOpposite.unop_injective
  exact inv_inv _

/-- The integral character of the actual complement in traversal order is uniquely
determined by its value on the positive meridian. -/
theorem traversalCharacter_unique (χ : P.TraversalGroup →* Multiplicative ℤ)
    (hχ : χ P.traversalMarking.meridian = Multiplicative.ofAdd 1) :
    χ = P.traversalMarking.character := by
  let : PathConnectedSpace (OpenComplement f) := P.onto.pathConnectedSpace P.covering.continuous
  let χ' : FundamentalGroup (OpenComplement f) P.basepoint →* Multiplicative ℤ :=
    { toFun := fun g => χ (MulOpposite.op g)
      map_one' := χ.map_one
      map_mul' := fun x y => by rw [MulOpposite.op_mul, map_mul, mul_comm] }
  let E : ℤ ≃+ ((TauCeti.singularChains ℤ).obj (TopCat.of (OpenComplement f))).homology 1 := P.baseH1.some.toAddEquiv
  let L (φ : FundamentalGroup (OpenComplement f) P.basepoint →* Multiplicative ℤ) :
      ℤ →+ ℤ := (homologyLift P.basepoint φ).comp E.toAddMonoidHom
  let v (g : FundamentalGroup (OpenComplement f) P.basepoint) : ℤ :=
    E.symm (hurewiczHomologyAddEquiv (X := TopCat.of (OpenComplement f)) P.basepoint
      (Additive.ofMul (Group.Abelianization.of g)))
  have ev (φ : FundamentalGroup (OpenComplement f) P.basepoint →* Multiplicative ℤ) (g) :
      L φ (v g) = (φ g).toAdd := by
    change homologyLift P.basepoint φ (E (E.symm _)) = _
    rw [E.apply_symm_apply, homologyLift_hurewiczHomologyAddEquiv]
    rfl
  have mult (u : ℤ →+ ℤ) (z : ℤ) : u z = z * u 1 := by
    simpa only [zsmul_eq_mul, Int.cast_id, mul_one] using u.map_zsmul z 1
  have pos : L P.character (v P.marking.meridian) = 1 := (ev _ _).trans (congrArg Multiplicative.toAdd P.marking.positive)
  have vne : v P.marking.meridian ≠ 0 := by
    intro h
    rw [h, map_zero] at pos
    omega
  have hL : L χ' = L P.character := by
    apply AddMonoidHom.ext_int
    apply mul_left_cancel₀ vne
    rw [← mult, ← mult, pos, ev]
    exact congrArg Multiplicative.toAdd hχ
  ext g
  exact Multiplicative.toAdd.injective ((ev χ' g.unop).symm.trans
    ((DFunLike.congr_fun hL (v g.unop)).trans (ev P.character g.unop)))

/-- An isomorphism matching the meridian up to conjugation automatically
identifies the normalized characters and induces a Laurent-module isomorphism. -/
def moduleEquivOfMeridianIso {H : Type} [Group H] (b : Alexander.Marking H)
    (e : P.TraversalGroup ≃* H) (hm : IsConj (e P.traversalMarking.meridian) b.meridian) :
    Alexander.Carrier P.traversalMarking ≃ₗ[LaurentPolynomial ℤ] Alexander.Carrier b := by
  let v := (isConj_iff.mp hm).choose
  let u := e.trans (MulAut.conj v)
  have hu : u P.traversalMarking.meridian = b.meridian := (isConj_iff.mp hm).choose_spec
  have hc := P.traversalCharacter_unique (b.character.comp u.toMonoidHom)
    (show b.character (u P.traversalMarking.meridian) = _ from
      (congrArg b.character hu).trans b.positive)
  exact Alexander.equivOfMarkedIso _ _ u (DFunLike.congr_fun hc) hu

end EmbeddedSurfaces.Geometry.MeridianCover

namespace EmbeddedSurfaces.Paper
open Geometry Alexander

variable {X : ClosedOriented 4} {F F' : SurfaceIn X} {K : ClassicalKnot}
  {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
  (P : MeridianCover F.parametrization F.surface.orientation X.orientation)
  (Q : MeridianCover K.val o₁ o₃)
  (R : MeridianCover F'.parametrization F'.surface.orientation X.orientation)

/-- Disk-stage Alexander calculation for actual geometric covers. The group
identification and its two markings express the remaining geometric input. -/
def diskCoverSplitting (e : R.TraversalGroup ≃* Disk.Pushout P.traversalMarking Q.traversalMarking)
    (hc : ∀ x, (Disk.marking P.traversalMarking Q.traversalMarking).character (e x) =
      R.traversalMarking.character x)
    (hm : e R.traversalMarking.meridian = (Disk.marking P.traversalMarking Q.traversalMarking).meridian) :
    R.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] (P.AlexanderModule × Q.AlexanderModule) :=
  R.alexanderComparison.trans ((equivOfMarkedIso _ _ e hc hm).trans
    ((diskAlexander P.traversalMarking Q.traversalMarking).trans
      (P.alexanderComparison.symm.prodCongr Q.alexanderComparison.symm)))

/-- Rim-stage Alexander calculation for actual geometric covers. The slope in
the old group commutes with its meridian and has zero integral character. -/
def rimCoverSplitting (h : P.TraversalGroup) (comm : Commute P.traversalMarking.meridian h)
    (hz : P.traversalMarking.character h = 1)
    (e : R.TraversalGroup ≃* Rim.Pushout P.traversalMarking Q.traversalMarking h comm)
    (hc : ∀ x, (Rim.marking P.traversalMarking Q.traversalMarking h comm).character (e x) =
      R.traversalMarking.character x)
    (hm : e R.traversalMarking.meridian = (Rim.marking P.traversalMarking Q.traversalMarking h comm).meridian) :
    R.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] (P.AlexanderModule × Q.AlexanderModule) :=
  R.alexanderComparison.trans ((equivOfMarkedIso _ _ e hc hm).trans
    ((rimAlexander P.traversalMarking Q.traversalMarking h comm hz).trans
      (P.alexanderComparison.symm.prodCongr Q.alexanderComparison.symm)))

/-- Disk-stage splitting with the positive meridian specified only up to conjugacy. -/
def diskCoverSplittingOfMeridianIso
    (e : R.TraversalGroup ≃* Disk.Pushout P.traversalMarking Q.traversalMarking)
    (hm : IsConj (e R.traversalMarking.meridian) (Disk.marking P.traversalMarking Q.traversalMarking).meridian) :
    R.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] (P.AlexanderModule × Q.AlexanderModule) :=
  R.alexanderComparison.trans ((R.moduleEquivOfMeridianIso _ e hm).trans
    ((diskAlexander P.traversalMarking Q.traversalMarking).trans
      (P.alexanderComparison.symm.prodCongr Q.alexanderComparison.symm)))

/-- Rim-stage splitting with the positive meridian specified only up to conjugacy. -/
def rimCoverSplittingOfMeridianIso (h : P.TraversalGroup) (comm : Commute P.traversalMarking.meridian h)
    (hz : P.traversalMarking.character h = 1)
    (e : R.TraversalGroup ≃* Rim.Pushout P.traversalMarking Q.traversalMarking h comm)
    (hm : IsConj (e R.traversalMarking.meridian) (Rim.marking P.traversalMarking Q.traversalMarking h comm).meridian) :
    R.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] (P.AlexanderModule × Q.AlexanderModule) :=
  R.alexanderComparison.trans ((R.moduleEquivOfMeridianIso _ e hm).trans
    ((rimAlexander P.traversalMarking Q.traversalMarking h comm hz).trans
      (P.alexanderComparison.symm.prodCongr Q.alexanderComparison.symm)))

end EmbeddedSurfaces.Paper

#print axioms EmbeddedSurfaces.Geometry.MeridianCover.deckAction_hurewicz
#print axioms EmbeddedSurfaces.Geometry.MeridianCover.alexanderComparison
#print axioms EmbeddedSurfaces.Geometry.MeridianCover.alexanderComparison_hurewicz
#print axioms EmbeddedSurfaces.Paper.diskCoverSplitting
#print axioms EmbeddedSurfaces.Paper.rimCoverSplitting

#print axioms EmbeddedSurfaces.Geometry.MeridianCover.traversalCharacter_unique
#print axioms EmbeddedSurfaces.Geometry.MeridianCover.moduleEquivOfMeridianIso
#print axioms EmbeddedSurfaces.Paper.diskCoverSplittingOfMeridianIso
#print axioms EmbeddedSurfaces.Paper.rimCoverSplittingOfMeridianIso
