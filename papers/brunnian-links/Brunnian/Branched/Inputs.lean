module

public import Brunnian.Branched.CyclicGroup
public import Brunnian.Geometry.Pasting

/-!
# Statements for covering spaces and geometric inputs

The ordinary covering statements in Classification are proved from Mathlib
in Monodromy, Arbitrary and Whiskers. The last specifies basings and the endpoint
criterion for two lifts to agree over a chosen point. It makes no mention
of a link, a meridian, a free group, or a filling.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Set Function

/-- The index theorem for ordinary connected covers, in arbitrary dimension. -/
def IndexTheorem : Prop :=
  ∀ {n d : ℕ} {X Y : Body n} {f : V → V}, SmoothCoverOn d f X.pts Y.pts →
    ∀ {φ : X.π →* Y.π}, Induces X Y f φ → Injective φ ∧ φ.range.index = d

/-- The lifting criterion into a normal cover. Changing the chosen point
over the image of the source point does not affect existence in this case. -/
def ContinuousLift : Prop :=
  ∀ {X Y Z : Four} (p : Cover X Y), p.π.range.Normal →
    ∀ {f : V → V} {φ : Z.π →* Y.π}, Induces Z Y f φ → φ.range ≤ p.π.range →
    ∀ z ∈ Z.pts, ∀ x ∈ X.pts, p.f x = f z →
      ∃ l, MapsTo l Z.pts X.pts ∧ ContinuousOn l Z.pts ∧ EqOn (p.f ∘ l) f Z.pts ∧ l z = x

/-- Lifting a smooth embedding of a simply connected source from a
specified sheet. Smoothness follows from the local smooth inverse. -/
def SimpleLift : Prop :=
  ∀ {n d : ℕ} {X Y : Four} {A : Body n} {f : V → V},
    SmoothCoverOn d f X.pts Y.pts → Subsingleton A.π →
    ∀ {a : V → V}, IsEmb a A.pts Y.pts →
    ∀ x ∈ X.pts, f x = a A.base →
      ∃ l, IsEmb l A.pts X.pts ∧ EqOn (f ∘ l) a A.pts ∧ l A.base = x

/-- Standard based lifting by whiskers in a normal cover. Altering the
whisker by g conjugates the induced homomorphism by g. Two choices land
at the same point exactly when their difference belongs to the subgroup. -/
def WhiskerLift : Prop :=
  ∀ {n : ℕ} {X Y : Four} {A : Body n} (p : Cover X Y), p.π.range.Normal →
    ∀ (a : Emb A Y), a.π.range ≤ p.π.range →
    ∃ l : Y.π → Emb A X, (∀ g, EqOn (p.f ∘ (l g).f) a.f A.pts ∧
      ∀ x, p.π ((l g).π x) = g * a.π x * g⁻¹) ∧
      ∀ g h, (l g).f A.base = (l h).f A.base ↔ g * h⁻¹ ∈ p.π.range

structure Classification : Prop where
  index : IndexTheorem
  continuous : ContinuousLift
  simple : SimpleLift
  whisker : WhiskerLift

/-- The fixed models used as sources of ordinary lifts. -/
structure Sources : Prop where
  standard : HandleFacts
  products : ProductInputs
  capBody : ∃ A : Four, A.pts = cap ∧ Subsingleton A.π
  ballBody : ∃ A : Body 3, A.pts = disk 3 ∧ Subsingleton A.π
  circle : ∃ A : Body 1, A.pts = sphere 1

/-- Inputs for the geometric comparison with ordinary surgery. -/
structure Inputs : Prop extends Models, Sources where
  surgery : SurgeryInputs
  closed : ClosedSurgery
  attach : Basis.CollarExtension

theorem seam_connected (P : HandleFacts) : IsConnected seam := by
  obtain ⟨H,hH⟩ := P.model
  obtain ⟨D,_,hD,_⟩ := P.seamIso hH
  rw [hH,P.boundary] at hD
  exact hD ▸ D.isConnected

theorem cyclic_exterior (P : Sources) (E : Four) (he : Diffeomorphic E.pts handle) :
    Nonempty (Zed ≃* E.π) := by
  obtain ⟨H,hH⟩ := P.standard.model
  obtain ⟨e⟩ := (P.standard.seamIso hH).cyclic P.products
  obtain ⟨k,_,hk⟩ := Emb.of_diffeomorphic E H (hH.symm ▸ he)
  exact ⟨e.trans (k.equiv hk).symm⟩

end Brunnian.Branched
