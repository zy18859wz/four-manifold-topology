import EmbeddedSurfaces.Surface.LabelTwistGenerators

/-! The dual-orbit premise follows from the usual twist intersection
formula. We only use its specialization i(d,T_c^n d)=n for i(c,d)=1. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Labels
variable {S : ClosedOriented 2}

/-- Geometric intersection number as an attained minimum over the
representatives of these two actual unoriented isotopy classes. -/
def MinimumIntersection (S : ClosedOriented 2) (c d : CurveClass S) (n : ℕ) : Prop :=
  MeetIn S c d n ∧ ∀ m, MeetIn S c d m → n ≤ m

theorem MinimumIntersection.unique {c d : CurveClass S} {n m : ℕ}
    (hn : MinimumIntersection S c d n) (hm : MinimumIntersection S c d m) : n=m :=
  le_antisymm (hn.2 m hm.1) (hm.2 n hn.1)

def TwistAction.ofIntersection (twist : CurveClass S → MappingClass S)
    (fixes : ∀ c,twist c • c=c)
    (natural : ∀ (f : MappingClass S) c,twist (f • c)=f*twist c*f⁻¹)
    (intersection : ∀ {c d},MeetOnce S c d → ∀ n : ℕ,
      MinimumIntersection S d (twist c ^ n • d) n) : TwistAction S where
  twist := twist
  fixes := fixes
  natural := natural
  dualOrbit {c d} h n m eqn := by
    change twist c ^ n • d=twist c ^ m • d at eqn
    have hn:=intersection h n
    rw [eqn] at hn
    exact hn.unique (intersection h m)

end EmbeddedSurfaces.Geometry.Labels
#print axioms EmbeddedSurfaces.Geometry.Labels.TwistAction.ofIntersection
