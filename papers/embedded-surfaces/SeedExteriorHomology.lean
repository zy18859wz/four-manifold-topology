import SignedCyclicCover
import MarkedAbelianization
import EmbeddedSurfaces.Geometry.SeedMeridian
import EmbeddedSurfaces.Geometry.RimFraming
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic

/-! Integral first homology and the signed kernel cover of the actual round
seed complement, computed with the loop going once around its normal circle. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Seed.Meridian
open TauCeti.HurewiczOne OAI.AlgebraicTopology.VanKampen RimIncidence
open Set Topology
variable {g : ℕ} (s : surface g) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)

private theorem exterior_pathConnected : PathConnectedSpace (Complement.Round g p L) := by
  let : ConnectedSpace (StandardSphere 4) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]; norm_num) _
      (by norm_num : (0:ℝ) ≤ 1))
  exact Rim.codimensionTwo_pathConnected (A := Euclid 2) (B := Euclid 4) (by simp [Euclid])
    (round_embedding p L g) (isCompact_range (round_embedding p L g).isEmbedding.continuous).isClosed

/-- The signed cyclic group isomorphism in Mathlib's fundamental-group convention. -/
def signedGroup : FundamentalGroup (Complement.Round g p L) (roundCircle s p L 1) ≃* Multiplicative ℤ :=
  (MulEquiv.opOp _).trans ((signed s p L).op.trans MulOpposite.opMulEquiv.symm)

/-- Degree-one Hurewicz takes the signed meridian identification to an
integral first homology isomorphism for the actual complement in the sphere. -/
def exteriorH1 : Homology 1 (Complement.Round g p L) ≃ₗ[ℤ] ℤ := by
  letI := exterior_pathConnected (g := g) p L
  exact ((hurewiczHomologyAddEquiv (X := TopCat.of (Complement.Round g p L)) (roundCircle s p L 1)).symm.trans
    (((signedGroup s p L).abelianizationCongr.trans
      Group.Abelianization.equivOfComm.symm).toAdditive)).toIntLinearEquiv

/-- The actual parametrized, positively turning circle in the model normal plane. -/
def onceAround : Path (roundCircle s p L 1) (roundCircle s p L 1) :=
  (Rim.Cutoff.turns 1).map (roundCircle s p L).continuous

theorem signed_onceAround : signedGroup s p L (FundamentalGroup.fromPath (.mk (onceAround s p L))) =
    Multiplicative.ofAdd 1 := by
  have h := Rim.Cutoff.winding_turns (1 : ℤ)
  have h' := (winding (1:Circle)).symm_apply_eq.mpr h.symm
  change signed s p L (onLoops (roundCircle s p L) 1 (toLoop (.mk (Rim.Cutoff.turns 1)))) = _
  rw [← h']
  exact signed_meridian s p L

/-- Once the two global orientations and their positive-chart comparison are
given, the explicit round seed has a connected signed cover. -/
def signedCover (oS : Orientation 2 (surface g)) (oX : Orientation 4 (StandardSphere 4))
    (pos : IsPositiveMeridian (roundMap p L g) oS oX (onceAround s p L).toContinuousMap) :
    MeridianCover (roundMap p L g) oS oX := by
  let U : TopologicalSpace.Opens (StandardSphere 4) := ⟨_,
    (isCompact_range (round_embedding p L g).isEmbedding.continuous).isClosed.isOpen_compl⟩
  let : ChartedSpace (Euclid 4) (Complement.Round g p L) := inferInstanceAs (ChartedSpace (Euclid 4) U)
  let := ChartedSpace.locallyPathConnectedSpace (Euclid 4) (Complement.Round g p L)
  let := SignedCyclicCover.manifold_semilocally 4 (Complement.Round g p L)
  let := exterior_pathConnected (g := g) p L
  exact MeridianCover.ofCharacter (roundMap p L g) oS oX (signedGroup s p L).toMonoidHom
    ⟨(exteriorH1 s p L).symm⟩ (onceAround s p L) pos (signed_onceAround s p L)

/-- Every signed cyclic cover of the model seed has trivial fundamental group,
including covers whose chosen sheet lies away from the explicit model meridian. -/
theorem coverFundamentalGroup_trivial {oS : Orientation 2 (surface g)} {oX : Orientation 4 (StandardSphere 4)}
    (P : MeridianCover (roundMap p L g) oS oX) : Subsingleton (FundamentalGroup P.total (P.lift 0)) := by
  let s : surface g := Classical.choice inferInstance
  let e := (P.atPoint (roundCircle s p L 1)).trans (signed s p L)
  let h := P.fundamentalGroupEquivKernel.trans P.traversalKernelEquiv
  have trivial (k : P.traversalMarking.character.ker) : k = 1 := by
    apply Subtype.ext
    apply e.injective
    have hk : P.inCoordinates e (e k.val) = 1 := by
      unfold MeridianCover.inCoordinates
      simpa only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply] using (show P.traversalMarking.character k.val = 1 from k.property)
    have hx := (P.coordinateCharacter_zero_iff e (e k.val)).mp hk
    rw [commutator_eq_bot] at hx
    exact hx.trans (e.map_one.symm)
  exact ⟨fun a b => h.injective ((trivial (h a)).trans (trivial (h b)).symm)⟩

/-- The first Alexander module of the round seed is zero for any signed cover. -/
theorem alexander_trivial {oS : Orientation 2 (surface g)} {oX : Orientation 4 (StandardSphere 4)}
    (P : MeridianCover (roundMap p L g) oS oX) : Subsingleton P.AlexanderModule := by
  let G := FundamentalGroup P.total (P.lift 0)
  let : Subsingleton G := coverFundamentalGroup_trivial p L P
  have ha : Subsingleton (Group.Abelianization G) := by
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := Group.Abelianization.surjective_of G x
    obtain ⟨b,rfl⟩ := Group.Abelianization.surjective_of G y
    exact congrArg _ (Subsingleton.elim a b)
  let u := hurewiczHomologyAddEquiv (X := TopCat.of P.total) (P.lift 0)
  exact u.toEquiv.subsingleton_congr.mp ha

end EmbeddedSurfaces.Geometry.Seed.Meridian
