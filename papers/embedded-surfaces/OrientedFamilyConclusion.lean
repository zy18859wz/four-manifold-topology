import ChangeFamilyOrientation
import OrientedKnotSupply

/-! Select orientations on an infinite subsequence and construct the covers
of these very same actual surfaces from the chart turns. -/
noncomputable section
open Function Set Topology OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace EmbeddedSurfaces.Geometry.Rim.History
open Seed KnotChoice
variable {S : ClosedOriented 2} {X : ClosedOriented 4}
variable {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
local notation "Λ" => LaurentPolynomial ℤ

/-- For the existential theorem we may give an oriented embedded surface
either generator. Choose a single generator on an infinite subsequence;
this preserves the oriented inequivalence supplied by the signed rigidity proof. -/
theorem family_conclusion_of_turns {g : ℕ} (x : Orientation 4 X.carrier)
    (K : Covered o₁ o₃) (r₁ : IsRoundOrientation o₁) (r₃ : IsRoundOrientation o₃)
    (genus : HasGenus S g) (Y : ℕ→Embedded S X) (u : S.carrier) (norm : ∀ r,(Y r).NormalizedAt u)
    (rigid : ∀ r,topExtendable (Y r).surfaceIn=⊥)
    (distinct : ∀ r m,r≠m → ¬TopologicallyEquivalent (Y r).surfaceIn (Y m).surfaceIn)
    (alex : ∀ r,Nonempty (Alexander.Carrier (PhysicalLaurent.mark (Y r) u (norm r)) ≃ₗ[Λ] K.cover.AlexanderModule))
    (turns : ∀r,∃s : Orientation 2 S.carrier,ChartTurn ((Y r).reorient s x) u) :
    FamilyConclusion g (X.reorient x) K.knot := by
  classical
  choose os ht using turns
  obtain ⟨s,j,constant⟩:=constant_orientations S os
  let F (r : ℕ):=(Y (j r)).reorient s x
  have chart (r : ℕ) : ChartTurn (F r) u := constant r ▸ ht (j r)
  refine ⟨o₁,o₃,r₁,r₃,K.cover,fun r=>(F r).surfaceIn,?_,?_⟩
  · intro r m ne
    exact (Y (j r)).inequivalent_reorient (Y (j m)) s x (distinct _ _ (fun e=>ne (j.injective e)))
  · intro r
    have groups:=(Y (j r)).trivial_reorient s x (rigid (j r))
    obtain ⟨P,⟨e⟩⟩:=cover_at_turn (F r) u (norm (j r)) (chart r)
    exact ⟨genus,groups.1,groups.2,P,⟨e.trans (alex (j r)).some⟩⟩

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.family_conclusion_of_turns
