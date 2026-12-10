import EmbeddedSurfaces.Geometry.CoverCharacter
import EmbeddedSurfaces.Geometry.RimCodimension
import EmbeddedSurfaces.Topology.Puncture
import TauCeti.AlgebraicTopology.UniversalCover.Classification.DeckGroup

/-! The connected cover of a signed integral character, as an actual
quotient of the path-space universal cover. Positive monodromy prepends a
loop, whereas Tau Ceti's left fundamental group action prepends its inverse. -/
noncomputable section
namespace EmbeddedSurfaces.SignedCyclicCover
open TauCeti UniversalCover Topology
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X] [PathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X] {x : X} (χ : FundamentalGroup X x →* Multiplicative ℤ)
  (onto : Function.Surjective χ)

abbrev Total := SubgroupQuotient x χ.ker
abbrev projection := subgroupQuotientProj x χ.ker

/-- In ordinary fundamental-group and additive integer coordinates, the
forward deck transformation corresponds to minus one under the left action. -/
def deckEquiv : Multiplicative ℤ ≃* deck (projection χ) :=
  (QuotientGroup.quotientKerEquivOfSurjective χ onto).symm.trans (deckSubgroupQuotientProjEquivOfNormal x χ.ker)

def generator : deck (projection χ) := deckEquiv χ onto (.ofAdd (-1))

theorem power (i : ℤ) :
    generator χ onto ^ i = deckEquiv χ onto (Multiplicative.ofAdd (-i)) := by
  unfold generator
  rw [← map_zpow]
  apply congrArg
  apply Multiplicative.toAdd.injective
  simp

private theorem deck_on (g : FundamentalGroup X x) (u : TauCeti.UniversalCover x) :
    (deckEquiv χ onto (χ g)).val (subgroupQuotientMap x χ.ker u) =
      subgroupQuotientMap x χ.ker (g • u) := by
  have e : (QuotientGroup.quotientKerEquivOfSurjective χ onto).symm (χ g) = QuotientGroup.mk g :=
    (QuotientGroup.quotientKerEquivOfSurjective χ onto).injective (by rw [MulEquiv.apply_symm_apply]; rfl)
  unfold deckEquiv
  simp only [MulEquiv.trans_apply]
  rw [e]
  exact deckSubgroupQuotientProjEquivOfNormal_mk_apply x χ.ker g u

/-- The forward deck generator acts freely and transitively on every fibre. -/
theorem fibers (a b : Total χ) (h : projection χ a = projection χ b) :
    ∃! i : ℤ, ((generator χ onto).val ^ i) a = b := by
  induction a using Quotient.inductionOn with | _ u =>
    induction b using Quotient.inductionOn with | _ v =>
      have hh : v.proj = u.proj := h.symm
      obtain ⟨g,hg⟩ := (isQuotientCoveringMap (x₀ := x)).apply_eq_iff_mem_orbit.mp hh
      change g • u = v at hg
      refine ⟨-(χ g).toAdd,?_,?_⟩
      · dsimp only
        rw [← Subgroup.coe_zpow,power,neg_neg]
        change (deckEquiv χ onto (χ g)).val (subgroupQuotientMap x χ.ker u) = _
        rw [deck_on,hg]
        rfl
      · intro j hj
        rw [← Subgroup.coe_zpow,power] at hj
        have hz := TauCeti.Deck.eq_of_apply_eq (isCoveringMap_subgroupQuotientProj x χ.ker)
          (deckEquiv χ onto (.ofAdd (-j))) (deckEquiv χ onto (χ g))
          (e := subgroupQuotientMap x χ.ker u)
          (hj.trans (hg ▸ (deck_on χ onto g u).symm))
        have hh := congrArg Multiplicative.toAdd ((deckEquiv χ onto).injective hz)
        change -j = (χ g).toAdd at hh
        omega

/-- The canonical lift follows initial segments of the actual path. -/
def lift (γ : Path x x) : C(I,Total χ) :=
  ⟨fun t => subgroupQuotientMap x χ.ker (ofBasedPath x ((BasedPath.ofPath γ).initialSegmentFamily t)),
    (isQuotientCoveringMap_subgroupQuotientMap x χ.ker).continuous.comp
       ((continuous_ofBasedPath x).comp (BasedPath.continuous_initialSegmentFamily _))⟩

omit [PathConnectedSpace X] in
@[simp] theorem projection_lift (γ : Path x x) (t : I) :
    projection χ (lift χ γ t) = γ t := by
  change BasedPath.endpoint ((BasedPath.ofPath γ).initialSegmentFamily t) = _
  simp

/-- Signed monodromy for every loop, not just the chosen meridian. -/
theorem lift_endpoint (γ : Path x x) :
    lift χ γ 1 = ((generator χ onto).val ^ (χ (FundamentalGroup.fromPath (.mk γ))).toAdd)
      (lift χ γ 0) := by
  let g : FundamentalGroup X x := FundamentalGroup.fromPath (.mk γ)
  rw [← Subgroup.coe_zpow,power]
  have hz : Multiplicative.ofAdd (-(χ g).toAdd) = χ g⁻¹ := by simp
  change _ = (deckEquiv χ onto (Multiplicative.ofAdd (-(χ g).toAdd))).val _
  rw [hz]
  change subgroupQuotientMap x χ.ker (ofBasedPath x _) =
    (deckEquiv χ onto (χ g⁻¹)).val (subgroupQuotientMap x χ.ker (ofBasedPath x _))
  rw [deck_on,BasedPath.initialSegmentFamily_zero,BasedPath.initialSegmentFamily_one,ofBasedPath_ofPath]
  change _ = subgroupQuotientMap x χ.ker (g⁻¹ • mk x (Path.Homotopic.Quotient.refl x))
  rw [inv_smul_mk,Path.Homotopic.Quotient.trans_refl]

omit [LocallyPathConnectedSpace X] [PathConnectedSpace X] [SemilocallySimplyConnectedSpace X] in
/-- A character with positive value on one meridian is onto. -/
theorem onto_of_meridian (γ : Path x x)
    (hm : χ (FundamentalGroup.fromPath (.mk γ)) = Multiplicative.ofAdd 1) : Function.Surjective χ := by
  intro z
  refine ⟨(FundamentalGroup.fromPath (.mk γ)) ^ z.toAdd, ?_⟩
  rw [map_zpow,hm]
  apply Multiplicative.toAdd.injective
  simp

end EmbeddedSurfaces.SignedCyclicCover

namespace EmbeddedSurfaces.Geometry.MeridianCover
open SignedCyclicCover TauCeti Topology
variable {k : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    (f : Y → X) (oY : Orientation k Y) (oX : Orientation (k+2) X)
    [LocallyPathConnectedSpace (OpenComplement f)] [PathConnectedSpace (OpenComplement f)]
    [SemilocallySimplyConnectedSpace (OpenComplement f)] {x : OpenComplement f}
    (χ : FundamentalGroup (OpenComplement f) x →* Multiplicative ℤ)
    (h₁ : Nonempty (ℤ ≃ₗ[ℤ] Homology 1 (OpenComplement f)))
    (m : Path x x) (pos : IsPositiveMeridian f oY oX m.toContinuousMap)
    (winding : χ (FundamentalGroup.fromPath (.mk m)) = Multiplicative.ofAdd 1)

/-- Realize a positive meridional character by the connected subgroup
quotient of the actual universal cover. -/
def ofCharacter : MeridianCover f oY oX where
  baseH1 := h₁
  total := Total χ
  topology := inferInstance
  connected := inferInstance
  projection := SignedCyclicCover.projection χ
  covering := UniversalCover.isCoveringMap_subgroupQuotientProj x χ.ker
  onto := UniversalCover.subgroupQuotientProj_surjective x χ.ker
  generator := SignedCyclicCover.generator χ (onto_of_meridian χ m winding)
  fibers := SignedCyclicCover.fibers χ (onto_of_meridian χ m winding)
  lift := SignedCyclicCover.lift χ m
  positive := by
    convert pos using 1
    exact ContinuousMap.ext (SignedCyclicCover.projection_lift χ m)
  endpoint := by
    have e := lift_endpoint χ (onto_of_meridian χ m winding) m
    simpa [winding] using e

/-- The covering starts over the specified point. -/
theorem ofCharacter_basepoint : (ofCharacter f oY oX χ h₁ m pos winding).basepoint = x :=
  (projection_lift χ m 0).trans m.source

/-- The signed character recovered by monodromy of this cover is the input
character on every based loop, after the displayed equality of basepoints. -/
theorem ofCharacter_character (γ : Path x x) :
    let P := ofCharacter f oY oX χ h₁ m pos winding
    let hb := ofCharacter_basepoint f oY oX χ h₁ m pos winding
    P.character (FundamentalGroup.fromPath (.mk (γ.cast hb hb))) = χ (FundamentalGroup.fromPath (.mk γ)) := by
  let P := ofCharacter f oY oX χ h₁ m pos winding
  let hb := ofCharacter_basepoint f oY oX χ h₁ m pos winding
  letI : MulAction (Multiplicative ℤ) P.total :=
    MulAction.compHom P.total (zpowersHom _ P.generator.val)
  let v : P.projection ⁻¹' {P.basepoint} := ⟨P.lift 0,rfl⟩
  have hz : SignedCyclicCover.lift χ γ 0 = P.lift 0 := by
    change _ = SignedCyclicCover.lift χ m 0
    simp only [SignedCyclicCover.lift,ContinuousMap.coe_mk,BasedPath.initialSegmentFamily_zero]
  have h : P.quotientCover.fundamentalGroupToMulOpposite v (FundamentalGroup.fromPath (.mk (γ.cast hb hb))) =
      MulOpposite.op (χ (FundamentalGroup.fromPath (.mk γ))) := by
    apply P.quotientCover.fundamentalGroupToMulOpposite_apply_mk_eq (Γ := SignedCyclicCover.lift χ γ)
    · exact funext (SignedCyclicCover.projection_lift χ γ)
    · exact hz
    · exact (lift_endpoint χ (onto_of_meridian χ m winding) γ).trans
        (congrArg (fun v : Total χ => ((SignedCyclicCover.generator χ (onto_of_meridian χ m winding)).val ^
          (χ (FundamentalGroup.fromPath (.mk γ))).toAdd) v) hz)
  exact congrArg MulOpposite.unop h

end EmbeddedSurfaces.Geometry.MeridianCover

namespace EmbeddedSurfaces.SignedCyclicCover
open TauCeti Topology Set Geometry
/-- Each point of a locally Euclidean space has a simply connected
neighborhood, obtained by taking a ball strictly inside its chart. -/
theorem manifold_semilocally (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Euclid n) X] :
    SemilocallySimplyConnectedSpace X := by
  apply SemilocallySimplyConnectedSpace.of_forall_exists_mem_nhds_isSimplyConnected
  intro x
  let e := chartAt (Euclid n) x
  have hx : x ∈ e.source := mem_chart_source _ _
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let b : OpenPartialHomeomorph (Euclid n) (Euclid n) := .univBall (e x) r
  have bs (z : Euclid n) : z ∈ b.source := by simp [b]
  have bh (z : Euclid n) : b z ∈ e.target :=
    sub (by simpa [b,OpenPartialHomeomorph.univBall_target _ hr] using b.map_source (bs z))
  let j := b.trans e.symm
  have js : j.source = univ := eq_univ_iff_forall.mpr fun z => ⟨bs z,bh z⟩
  let E := ((Homeomorph.Set.univ (Euclid n)).symm.trans (Homeomorph.setCongr js.symm)).trans j.toHomeomorphSourceTarget
  have hj : (E 0).val = x := by
    change e.symm (b 0) = x
    rw [show b 0 = e x from OpenPartialHomeomorph.univBall_apply_zero _ _]
    exact e.left_inv hx
  exact ⟨j.target,j.open_target.mem_nhds (hj ▸ (E 0).property),
    E.toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance⟩
end EmbeddedSurfaces.SignedCyclicCover

namespace EmbeddedSurfaces.Geometry.MeridianCover
open TauCeti Topology Set SignedCyclicCover
/-- For a closed oriented surface embedded in a closed oriented four-manifold,
all the topological local hypotheses for the construction are automatic. -/
def ofSurfaceCharacter {X : ClosedOriented 4} (F : SurfaceIn X)
    (h₁ : Nonempty (ℤ ≃ₗ[ℤ] Homology 1 (OpenComplement F.parametrization)))
    {x : OpenComplement F.parametrization} (χ : FundamentalGroup _ x →* Multiplicative ℤ)
    (m : Path x x)
    (pos : IsPositiveMeridian F.parametrization F.surface.orientation X.orientation m.toContinuousMap)
    (winding : χ (FundamentalGroup.fromPath (.mk m)) = Multiplicative.ofAdd 1) :
    MeridianCover F.parametrization F.surface.orientation X.orientation := by
  let U : TopologicalSpace.Opens X.carrier :=
    ⟨(Set.range F.parametrization)ᶜ,(isCompact_range F.embedded.isEmbedding.continuous).isClosed.isOpen_compl⟩
  let : ChartedSpace (Euclid 4) (OpenComplement F.parametrization) := inferInstanceAs (ChartedSpace (Euclid 4) U)
  let := ChartedSpace.locallyPathConnectedSpace (Euclid 4) (OpenComplement F.parametrization)
  let := SignedCyclicCover.manifold_semilocally 4 (OpenComplement F.parametrization)
  let := Rim.surfaceComplement_pathConnected F
  exact ofCharacter F.parametrization F.surface.orientation X.orientation χ h₁ m pos winding

/-- The same realization for a classical smooth knot in the standard
three-sphere, with its supplied domain and ambient orientations. -/
def ofKnotCharacter (K : ClassicalKnot) (o₁ : Orientation 1 (StandardSphere 1))
    (o₃ : Orientation 3 (StandardSphere 3))
    (h₁ : Nonempty (ℤ ≃ₗ[ℤ] Homology 1 (OpenComplement K.val)))
    {x : OpenComplement K.val} (χ : FundamentalGroup _ x →* Multiplicative ℤ)
    (m : Path x x) (pos : IsPositiveMeridian K.val o₁ o₃ m.toContinuousMap)
    (winding : χ (FundamentalGroup.fromPath (.mk m)) = Multiplicative.ofAdd 1) :
    MeridianCover K.val o₁ o₃ := by
  let closed := (isCompact_range K.property.isEmbedding.continuous).isClosed
  let U : TopologicalSpace.Opens (StandardSphere 3) := ⟨(Set.range K.val)ᶜ,closed.isOpen_compl⟩
  let : ChartedSpace (Euclid 3) (OpenComplement K.val) := inferInstanceAs (ChartedSpace (Euclid 3) U)
  let := ChartedSpace.locallyPathConnectedSpace (Euclid 3) (OpenComplement K.val)
  let := SignedCyclicCover.manifold_semilocally 3 (OpenComplement K.val)
  letI : ConnectedSpace (StandardSphere 3) := (roundSphere 3 (by decide) o₃).connected
  let := Rim.codimensionTwo_pathConnected (A := Euclid 1) (B := Euclid 3)
    (by simp [Euclid]) K.property closed
  exact ofCharacter K.val o₁ o₃ χ h₁ m pos winding

end EmbeddedSurfaces.Geometry.MeridianCover
