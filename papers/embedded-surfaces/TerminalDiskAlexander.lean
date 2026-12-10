import MarkedSurfaceCover
import EmbeddedSurfaces.Geometry.SeedDiskAssembly
import EmbeddedSurfaces.Algebra.IndexedDiskAlexander
import Mathlib.Algebra.DirectSum.Module

/-! The meridional Alexander module of the entire geometric disk-surgery stage. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace EmbeddedSurfaces.Geometry.Seed.DiskAssembly
open Rim Rim.Cutoff RimIncidence DiskHistory OAI.AlgebraicTopology.VanKampen

variable {g : ℕ} (arcs : Fin g → LongArc) (s : ∀ i, Cutoff (arcs i))

/-- Classical knot data for a long arc, with the sign read on its actual normal circle. -/
structure SignedKnot (i : Fin g) where
  knot : ClassicalKnot
  domainOrientation : Orientation 1 (StandardSphere 1)
  ambientOrientation : Orientation 3 (StandardSphere 3)
  cover : MeridianCover knot.val domainOrientation ambientOrientation
  identification : OpenComplement (arcs i).arc ≃ₜ OpenComplement knot.val
  positive : cover.inCoordinates (sliceBaseChange (s i) cover identification) (meridian (s i).normalCircle 1) =
    Multiplicative.ofAdd 1

variable (D : ∀ i, SignedKnot arcs s i)
private abbrev km (i : Fin g) : Alexander.Marking (knotGroup arcs s i) :=
  (D i).cover.withCoordinateMeridian (sliceBaseChange (s i) (D i).cover (D i).identification)
    (meridian (s i).normalCircle 1) (D i).positive

private theorem generated (i : Fin g) : PositiveAbelianization.Generated (km arcs s D i) :=
  PositiveAbelianization.of_equiv _ ((D i).cover.markedAbelianization _)
    ((D i).cover.markedAbelianization_positive _ _ (D i).positive)

private def factors :
    Alexander.Carrier (IndexedDiskAlexander.fullMark (km arcs s D)) ≃ₗ[LaurentPolynomial ℤ]
      ((i : Fin g) → (D i).cover.AlexanderModule) :=
  (IndexedDiskAlexander.fullModule (km arcs s D) (generated arcs s D)).trans
    (LinearEquiv.piCongrRight fun i => ((D i).cover.geometricFactor _ _ (D i).positive).symm)

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (o : Orientation 2 (surface g)) (v : Orientation 4 (StandardSphere 4)) (hg : 0 < g)

private abbrev F := oriented p L arcs o v (List.finRange g) (List.nodup_finRange g)
private abbrev t := terminalMeridian p L arcs o v s hg
private abbrev pres := (terminal p L arcs o v s hg).choose
private abbrev b := IndexedDiskAlexander.fullMark (km arcs s D)
private abbrev gen := IndexedDiskAlexander.full_generated (km arcs s D) (generated arcs s D)

/-- Integral first homology of the actual terminal complement, derived from
its geometric group and the signed knot data. -/
def terminalH1 : Homology 1 (OpenComplement (preliminary p L arcs)) ≃ₗ[ℤ] ℤ :=
  SurfaceGroupCover.baseHomology (F arcs p L o v) (b arcs s D) (pres arcs s p L o v hg) (gen arcs s D)

variable (m : Path (t arcs s p L o v hg).1 (t arcs s p L o v hg).1)
    (pos : IsPositiveMeridian (preliminary p L arcs) o v m.toContinuousMap)
    (hm : toLoop (.mk m) = (t arcs s p L o v hg).2)

include hm in
private theorem positive_mark : pres arcs s p L o v hg (toLoop (.mk m)) = (b arcs s D).meridian :=
  (congrArg (pres arcs s p L o v hg) hm).trans (terminal p L arcs o v s hg).choose_spec

/-- Build the terminal signed cover directly from a positive representative
of the last overlap meridian. The construction uses only the input knot covers. -/
def terminalCover : MeridianCover (preliminary p L arcs) o v :=
  SurfaceGroupCover.cover (F arcs p L o v) (b arcs s D) (pres arcs s p L o v hg) (gen arcs s D) m pos
    (positive_mark arcs s D p L o v hg m hm)

/-- The positive deck action on the geometric terminal cover gives exactly
the product of the Alexander modules of the chosen classical knot covers. -/
def terminalAlexander :
    (terminalCover arcs s D p L o v hg m pos hm).AlexanderModule ≃ₗ[LaurentPolynomial ℤ]
      ((i : Fin g) → (D i).cover.AlexanderModule) :=
  (SurfaceGroupCover.coverModule (F arcs p L o v) (b arcs s D) (pres arcs s p L o v hg) (gen arcs s D) m pos
    (positive_mark arcs s D p L o v hg m hm)).trans (factors arcs s D)

/-- Finite direct-sum formulation of the preliminary-disk contribution
in the manuscript's total Alexander module formula. -/
def terminalDirectSum :
    (terminalCover arcs s D p L o v hg m pos hm).AlexanderModule ≃ₗ[LaurentPolynomial ℤ]
      DirectSum (Fin g) (fun i => (D i).cover.AlexanderModule) := by
  classical
  exact (terminalAlexander arcs s D p L o v hg m pos hm).trans
    (DirectSum.linearEquivFunOnFintype (LaurentPolynomial ℤ) (Fin g) (fun i => (D i).cover.AlexanderModule)).symm

/-- Build the signed cover and split its Laurent module from any one chart
circle whose transported class is the terminal meridian up to conjugacy. -/
def terminalAtChart {y : OpenComplement (preliminary p L arcs)}
    (q : Path (t arcs s p L o v hg).1 y) (γ : Path y y)
    (positive : IsPositiveMeridian (preliminary p L arcs) o v γ.toContinuousMap)
    (hc : IsConj (DisjointMeridian.atStart q (toLoop (.mk γ))) (t arcs s p L o v hg).2) :
    (P : MeridianCover (preliminary p L arcs) o v) ×
      (P.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] DirectSum (Fin g) (fun i => (D i).cover.AlexanderModule)) := by
  classical
  let e := pres arcs s p L o v hg
  have hw : IsConj (e (SurfaceGroupCover.rebase q (toLoop (.mk γ)))) (b arcs s D).meridian := by
    obtain ⟨u,hu⟩ := isConj_iff.mp hc
    apply isConj_iff.mpr
    refine ⟨e u,?_⟩
    exact (show e u * e (DisjointMeridian.atStart q (toLoop (.mk γ))) * (e u)⁻¹ = e (t arcs s p L o v hg).2
      by simpa only [map_mul,map_inv] using congrArg e hu).trans (terminal p L arcs o v s hg).choose_spec
  let result := SurfaceGroupCover.realizeAt (F arcs p L o v) (b arcs s D) e (gen arcs s D) q γ positive hw
  exact ⟨result.1,(result.2.trans (factors arcs s D)).trans
    (DirectSum.linearEquivFunOnFintype (LaurentPolynomial ℤ) (Fin g) (fun i => (D i).cover.AlexanderModule)).symm⟩

/-- For a previously chosen terminal cover, evaluation on the last actual
overlap meridian suffices to fix the sign of its Laurent coordinate. -/
def suppliedTerminalAlexander (P : MeridianCover (preliminary p L arcs) o v)
    (hp : P.inCoordinates (P.atPoint (t arcs s p L o v hg).1) (t arcs s p L o v hg).2 = Multiplicative.ofAdd 1) :
    P.AlexanderModule ≃ₗ[LaurentPolynomial ℤ] ((i : Fin g) → (D i).cover.AlexanderModule) := by
  let w := P.atPoint (t arcs s p L o v hg).1
  let e := w.trans (pres arcs s p L o v hg)
  let z := w.symm (t arcs s p L o v hg).2
  have he : e z = (b arcs s D).meridian :=
    (congrArg (pres arcs s p L o v hg) (w.apply_symm_apply _)).trans (terminal p L arcs o v s hg).choose_spec
  have hc := P.character_unique_at z hp ((b arcs s D).character.comp e.toMonoidHom)
    ((congrArg (b arcs s D).character he).trans (b arcs s D).positive)
  exact (P.alexanderComparison.trans (Alexander.equivOfCharacterIso _ _ e (DFunLike.congr_fun hc))).trans (factors arcs s D)

end EmbeddedSurfaces.Geometry.Seed.DiskAssembly
