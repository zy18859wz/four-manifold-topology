import MarkedParitySeed
import DiskSeedStart
import ActualHistoryTotal
import TerminalDiskAlexander

/-! Conditional signed-cover calculation for the exact disk family followed
by Alexander-trivial vertical replacements. -/
noncomputable section
open Function Set CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Seed.DiskSeedAlexander
open Rim.History Rim.Cutoff Rim RimIncidence FillTransport FramedSeedGroups
local notation "Λ" => LaurentPolynomial ℤ
variable {S : ClosedOriented 2} {X : ClosedOriented 4}

/-- Local geometric input at each replacement. Each knot's comparison
uses three positively evaluated chart meridians of the actual covers. -/
def TrivialSteps (B : Embedded S X) : (as : List (Site S)) → SignedCover B → SignedCover (B.perform as) → Prop
  | [],P,Q => P=Q
  | a::as,P,Q => ∃ P' : SignedCover (B.next a), ∃ step : CoverStep B a P P',
      Subsingleton step.cover.AlexanderModule ∧ TrivialSteps (B.next a) as P' Q

theorem reduces (B : Embedded S X) (as : List (Site S)) (P : SignedCover B) (Q : SignedCover (B.perform as))
    (cal : TrivialSteps B as P Q) (u : S.carrier) (norm : B.NormalizedAt u) :
    Nonempty (Q.AlexanderModule ≃ₗ[Λ] P.AlexanderModule) := by
  induction as generalizing B with
  | nil =>
    obtain rfl : P=Q := cal
    exact ⟨LinearEquiv.refl _ _⟩
  | cons a as ih =>
    obtain ⟨P',d,zero,rest⟩ := cal
    obtain ⟨e⟩ := ih (B.next a) P' Q rest (B.normalized_next a u norm)
    let first := B.next_splitting a u norm P d.cover P' d.compare d.oldDegree d.sliceDegree d.newDegree
    letI : Unique d.cover.AlexanderModule := uniqueOfSubsingleton 0
    exact ⟨e.trans (first.trans LinearEquiv.prodUnique)⟩

variable {g : ℕ} (hg : 0<g) (arcs : Fin g → LongArc) (s : ∀ i,Cutoff (arcs i))
    (localData : ∀ i,DiskAssembly.SignedKnot arcs s i)
local notation "o" => integralOrientation g hg
local notation "v" => fourSphereOrientation
local notation "S₄" => roundSphere 4 (by decide) v
local notation "pre" => DiskHistory.preliminary pole chart arcs
local notation "μ" => DiskAssembly.terminalMeridian pole chart arcs o v s hg

def castCover {f f' : surface g → StandardSphere 4} (h : f=f') (P : MeridianCover f o v) : MeridianCover f' o v := h ▸ P
private theorem castEquiv {f f' : surface g → StandardSphere 4} (h : f=f') (P : MeridianCover f o v) :
    Nonempty (P.AlexanderModule ≃ₗ[Λ] (castCover hg h P).AlexanderModule) := by
  cases h; exact ⟨LinearEquiv.refl _ _⟩

/-- The terminal Laurent module is the full finite product of the specified
classical knot modules on the actual disk inputs. -/
theorem product (B : Embedded (closedSurface g hg) S₄) (origin : B.map=pre)
    (as : List (Site (closedSurface g hg))) (P : SignedCover B) (Q : SignedCover (B.perform as))
    (cal : TrivialSteps B as P Q) (u : surface g) (norm : B.NormalizedAt u)
    (positive : let P₀ := castCover hg origin P; P₀.inCoordinates (P₀.atPoint (μ).1) (μ).2=Multiplicative.ofAdd 1) :
    Nonempty (Q.AlexanderModule ≃ₗ[Λ] ((i : Fin g) → (localData i).cover.AlexanderModule)) := by
  obtain ⟨e⟩ := reduces B as P Q cal u norm
  obtain ⟨j⟩ := castEquiv hg origin P
  exact ⟨e.trans (j.trans (DiskAssembly.suppliedTerminalAlexander arcs s localData pole chart o v hg _ positive))⟩

/-- Only the selected disk remains when all the others have zero Alexander module. -/
theorem prescribed (B : Embedded (closedSurface g hg) S₄) (origin : B.map=pre)
    (as : List (Site (closedSurface g hg))) (P : SignedCover B) (Q : SignedCover (B.perform as))
    (cal : TrivialSteps B as P Q) (u : surface g) (norm : B.NormalizedAt u)
    (positive : let P₀ := castCover hg origin P; P₀.inCoordinates (P₀.atPoint (μ).1) (μ).2=Multiplicative.ofAdd 1)
    (i : Fin g) (vanish : ∀ j, j≠i → Subsingleton (localData j).cover.AlexanderModule) :
    Nonempty (Q.AlexanderModule ≃ₗ[Λ] (localData i).cover.AlexanderModule) := by
  obtain ⟨e⟩ := product hg arcs s localData B origin as P Q cal u norm positive
  let f := LinearMap.proj (R:=Λ) (φ:=fun j => (localData j).cover.AlexanderModule) i
  apply Nonempty.intro (e.trans (LinearEquiv.ofBijective f ?_))
  constructor
  · intro x y eqn
    funext j
    by_cases hj : j=i
    · subst j; exact eqn
    · exact (vanish j hj).elim _ _
  · intro w
    refine ⟨Pi.single i w,?_⟩
    change (Pi.single i w : (j : Fin g) → (localData j).cover.AlexanderModule) i=w
    simp

end EmbeddedSurfaces.Geometry.Seed.DiskSeedAlexander
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskSeedAlexander.reduces
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskSeedAlexander.product
#print axioms EmbeddedSurfaces.Geometry.Seed.DiskSeedAlexander.prescribed
