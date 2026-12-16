module

public import Brunnian.Links.Absorption
public import Brunnian.Links.Retraction
public import Brunnian.Background.Surgery

/-! # Ordinary surgery, exterior and open complement data from classical inputs -/

@[expose] public section
noncomputable section
namespace Brunnian

open Set

/-- Tubular neighborhoods and triviality of the normal bundles of disjoint
oriented 2-spheres in the 4-sphere. The Euler numbers vanish because their
homology classes vanish. The conclusion only specifies the core images. -/
def NormalSpheres : Prop :=
  ∀ {ι : Type} [Finite ι] {L : ι → Region}, SphereSystem L (sphere 4) →
    ∃ u, Tubes cap (sphere 4) u ∧ ∀ i, u i '' belt = L i

theorem standard_links (h₄ : SimplyConnectedSpace ↥(sphere 4))
    (n : NormalSpheres) (f : SmoothReplacement) (p : TubeUniqueness) : LinkInputs where
  round := standard_sphere h₄
  tubular := n
  cut := standard_link_cut
  fill := by
    intro ι _ M c u t
    exact standard_link_fill f c t
  collar := by
    intro ι _ M c u t
    exact ⟨Ends.interior p c t,Ends.retraction t c.1⟩

end Brunnian
