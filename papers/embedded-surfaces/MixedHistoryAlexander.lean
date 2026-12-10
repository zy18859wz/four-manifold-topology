import MixedVolumeSeed
import PhysicalHistoryLaurent

/-! Alexander comparison on an actual chronological history, with chart
calibration only in the original disk history and the final geometric cover. -/
noncomputable section
open Function Set Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Seed.MixedHistoryAlexander
open Rim Rim.History Rim.Cutoff PhysicalLaurent RimIncidence FramedSeedGroups KnotAbelianization Alexander
local notation "Λ" => LaurentPolynomial ℤ

/-- An endpoint cover agrees with the signed exterior-group module once
its geometric character reads +1 on the actual tube circle. -/
def endpoint {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X)
    (q : S.carrier) (n : B.NormalizedAt q) (P : SignedCover B)
    (pos : P.inCoordinates (P.atPoint (B.section q)) (Boundary.meridian B.tube.boundary q)=.ofAdd 1) :
    P.AlexanderModule ≃ₗ[Λ] Carrier (mark B q n) := by
  let m := Boundary.meridian B.tube.boundary q
  let e := P.atPoint (B.section q)
  let p := P.withCoordinateMeridian e m pos
  have eqn := PositiveAbelianization.unique_character (generated B q n) p.character pos
  exact (P.geometricFactor e m pos).trans (equivOfCharacterIso p (mark B q n) (MulEquiv.refl _)
    (fun x => (DFunLike.congr_fun eqn x).symm))

variable {g : ℕ} (hg : 0<g) (arcs : Fin g → LongArc) (ss : ∀ i,Cutoff (arcs i))
    (D : ∀ i,DiskAssembly.SignedKnot arcs ss i)
local notation "o" => integralOrientation g hg
local notation "v" => fourSphereOrientation
local notation "S₄" => roundSphere 4 (by decide) v
local notation "pre" => DiskHistory.preliminary pole chart arcs
local notation "pair" => DiskAssembly.terminalMeridian pole chart arcs o v ss hg

def atExterior {f f' : surface g → StandardSphere 4} (h : f=f') : OpenComplement f ≃ₜ OpenComplement f' := by
  cases h; exact Homeomorph.refl _

def diskPoint (B : Embedded (closedSurface g hg) S₄) (origin : B.map=DiskHistory.preliminary pole chart arcs)
    (q : surface g) : OpenComplement (DiskHistory.preliminary pole chart arcs) := atExterior origin (B.section q)

variable (B : Embedded (closedSurface g hg) S₄) (origin : B.map=DiskHistory.preliminary pole chart arcs)
variable (q : surface g) (n : B.NormalizedAt q)

variable (p : Path (DiskAssembly.terminalMeridian pole chart arcs (integralOrientation g hg) fourSphereOrientation ss hg).1 (diskPoint hg arcs B origin q))
def diskBase : Exterior B q ≃* Loops (OpenComplement pre) (pair).1 :=
  (loopEquiv (atExterior origin).toHomotopyEquiv (B.section q)).trans (RoofStep.rebase p)

/-- The positive character at the initial surface basepoint, evaluated
on the last actual common disk-meridian in the based disk presentation. -/
def InitialSign : Prop := (mark B q n).character ((diskBase hg arcs ss B origin q p).symm (pair).2)=.ofAdd 1

private abbrev localMark (i : Fin g) := (D i).cover.withCoordinateMeridian
  (sliceBaseChange (ss i) (D i).cover (D i).identification) (meridian (ss i).normalCircle 1) (D i).positive

def disk_product (positive : InitialSign hg arcs ss B origin q n p) :
    Carrier (mark B q n) ≃ₗ[Λ] ((i : Fin g) → (D i).cover.AlexanderModule) := by
  let a := mark B q n
  let b := IndexedDiskAlexander.fullMark (localMark arcs ss D)
  let v₀ := diskBase hg arcs ss B origin q p
  let pres := DiskAssembly.terminal pole chart arcs o v ss hg
  let e := v₀.trans pres.choose
  let u := v₀.symm (pair).2
  have eu : e u=b.meridian := (congrArg pres.choose (v₀.apply_symm_apply _)).trans pres.choose_spec
  let m : Marking (Exterior B q) := ⟨a.character,u,positive⟩
  have gen := PositiveAbelianization.of_equiv m n.choose positive
  have eqn := PositiveAbelianization.unique_character gen (b.character.comp e.toMonoidHom)
    ((congrArg b.character eu).trans b.positive)
  have localGen i : PositiveAbelianization.Generated (localMark arcs ss D i) :=
    PositiveAbelianization.of_equiv _ ((D i).cover.markedAbelianization _) ((D i).cover.markedAbelianization_positive _ _ (D i).positive)
  exact (equivOfCharacterIso a b e (DFunLike.congr_fun eqn)).trans
    ((IndexedDiskAlexander.fullModule _ localGen).trans
      (LinearEquiv.piCongrRight fun i => ((D i).cover.geometricFactor _ _ (D i).positive).symm))

/-- All replacements in the list remain visible as Laurent summands.
Only the final surface is supplied with a geometric cover. -/
def all_sites (positive : InitialSign hg arcs ss B origin q n p) (as : List (Site (closedSurface g hg)))
    (Q : SignedCover (B.perform as))
    (last : Q.inCoordinates (Q.atPoint ((B.perform as).section q)) (Boundary.meridian (B.perform as).tube.boundary q)=.ofAdd 1) :
    Q.AlexanderModule ≃ₗ[Λ] ((i : Fin g) → (D i).cover.AlexanderModule) × PhysicalLaurent.additions as :=
  (endpoint (B.perform as) q (B.normalized_history q as n) Q last).trans
    ((PhysicalLaurent.history B q n as).trans ((disk_product hg arcs ss D B origin q n p positive).prodCongr
      (LinearEquiv.refl _ _)))

/-- Group Alexander-triviality of the tied knots suffices throughout the
history. Only the distinguished disk can contribute to the terminal H₁. -/
def prescribed (positive : InitialSign hg arcs ss B origin q n p) (as : List (Site (closedSurface g hg)))
    (Q : SignedCover (B.perform as))
    (last : Q.inCoordinates (Q.atPoint ((B.perform as).section q)) (Boundary.meridian (B.perform as).tube.boundary q)=.ofAdd 1)
    (trivial : ∀ a∈as, Subsingleton (Carrier (siteMark a))) (i : Fin g)
    (others : ∀ j,j≠i → Subsingleton (D j).cover.AlexanderModule) :
    Q.AlexanderModule ≃ₗ[Λ] (D i).cover.AlexanderModule := by
  let e := (endpoint _ _ (B.normalized_history q as n) Q last).trans (trivial_history B q n as trivial)
  let d := disk_product hg arcs ss D B origin q n p positive
  let f := LinearMap.proj (R:=Λ) (φ:=fun j => (D j).cover.AlexanderModule) i
  refine (e.trans d).trans (LinearEquiv.ofBijective f ⟨?_,?_⟩)
  · intro x y h
    funext j
    by_cases he : j=i
    · subst j; exact h
    · exact (others j he).elim _ _
  · intro w
    refine ⟨Pi.single i w,?_⟩
    change (Pi.single i w : (j : Fin g) → (D j).cover.AlexanderModule) i=w
    simp

end EmbeddedSurfaces.Geometry.Seed.MixedHistoryAlexander
#print axioms EmbeddedSurfaces.Geometry.Seed.MixedHistoryAlexander.endpoint
#print axioms EmbeddedSurfaces.Geometry.Seed.MixedHistoryAlexander.disk_product
#print axioms EmbeddedSurfaces.Geometry.Seed.MixedHistoryAlexander.all_sites
#print axioms EmbeddedSurfaces.Geometry.Seed.MixedHistoryAlexander.prescribed
