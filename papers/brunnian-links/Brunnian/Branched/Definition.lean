module

public import Brunnian.Links.Cores
public import Brunnian.CoverGroups.Branch
public import Brunnian.Cyclic.Definition
public import Mathlib.Basic.Complex.Basic

/-!
# Cyclic branched coverings of a marked sphere

The first definition has no basepoints, choices of words, or markings of
the other components. The second records a lift of all the link data and
the comparisons to the free group in a specified meridian basis.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set CoverGroups

/-- A smooth covering on actual regions, with no chosen basepoints. -/
structure SmoothCoverOn (d : ℕ) (f : V → V) (X Y : Region) : Prop where
  maps : MapsTo f X Y
  onto : SurjOn f X Y
  cover : IsCoveringMap (maps.restrict f X Y)
  localDiff : LocalDiffOn f X Y
  degree : ∀ y ∈ Y, Finite {x : X // f x.val = y} ∧ Nat.card {x : X // f x.val = y} = d

/-- The normal complex coordinate on the cap. -/
def normalCoord (x : V) : ℂ := ⟨x 0,x 1⟩

/-- Raise the first two coordinates, regarded as a complex number, to
the power d, leaving all other coordinates untouched. The restrictions
to the solid handle and the cap agree on their common boundary. -/
def normalPower (d : ℕ) (x : V) : V := fun j =>
  if j = 0 then (normalCoord x ^ d).re else
    if j = 1 then (normalCoord x ^ d).im else x j

/-- A d-fold smooth cyclic branched covering q of the round sphere.
Here u is the tube downstairs and v is the tube upstairs. Cyclicity for
an unknotted branch locus follows from the exterior group calculation. -/
structure CyclicBranched (u v q : V → V) (d : ℕ) : Prop where
  order : 2 ≤ d
  base : IsEmb u cap (int4 (sphere 4))
  lift : IsEmb v cap (int4 (sphere 4))
  maps : MapsTo q (sphere 4) (sphere 4)
  smooth : SmoothOn q (sphere 4)
  formula : ∀ z ∈ cap, q (v z) = u (normalPower d z)
  full : ∀ x ∈ sphere 4, q x ∈ u '' cap ↔ x ∈ v '' cap
  exterior : SmoothCoverOn d q (sphere 4 \ v '' int4 cap) (sphere 4 \ u '' int4 cap)
  away : SmoothCoverOn d q (sphere 4 \ v '' belt) (sphere 4 \ u '' belt)

/-- The whole solid tube over each nonbranch component, not only its
zero section. The family has exactly one chart for each sheet. -/
structure LiftedTubes {ι : Type} (D : LinkData ι) (i : ι) (d : ℕ)
    (q : V → V) (u : SheetLabel i d → V → V) : Prop where
  formula : ∀ t z, z ∈ cap → q (u t z) = D.u t.2.val z
  full : ∀ (k : {k // k ≠ i}) (x : V), x ∈ sphere 4 →
    (q x ∈ D.u k.val '' cap ↔ ∃ j, x ∈ u (j,k) '' cap)

/-- The covering of the ordinary surgeries and the surgery on the single
lifted core. Its base map extends the specified exterior covering. -/
structure SurgeryLift {ι : Type} (D : LinkData ι) (i : ι) (d : ℕ) (q : V → V)
    (F : LinkData (Option (SheetLabel i d))) (Λ : LinkData (SheetLabel i d)) where
  P : Cover F.Y D.Y
  degree : P.Degree d
  exterior : ∀ x ∈ drill handle F.Y.pts F.v,
    P.f x ∈ drill handle D.Y.pts D.v ∧ D.p (P.f x) = q (F.p x)
  branch : ∀ z ∈ seam, P.f (F.v none z) = D.v i (normalPower d z)
  lifts : ∀ t z, z ∈ seam → P.f (F.v (some t) z) = D.v t.2.val z
  operate : ∃ v p, Surgery F.Y.pts Λ.Y.pts (F.v none) v p

/-- Marked covering data. F includes the branch sphere. Λ is the link
of all other lifted spheres. The basis b upstairs is tracked first in
the kernel, then in the quotient obtained by filling the branch sphere. -/
structure BranchedLink {ι : Type} [DecidableEq ι] (D : LinkData ι)
    (b : FreeGroup ι ≃* D.X.π) (i : ι) (d : ℕ) [NeZero d] where
  q : V → V
  F : LinkData (Option (SheetLabel i d))
  Λ : LinkData (SheetLabel i d)
  model : CyclicBranched (D.u i) (F.u none) q d
  tubes : LiftedTubes D i d q Λ.u
  same : ∀ t, Λ.u t = F.u (some t)
  preimage : ∀ x ∈ sphere 4, q x ∈ D.X.pts ↔ x ∈ F.X.pts
  p : Cover F.X D.X
  pMap : p.f = q
  degree : p.Degree d
  range : p.π.range = ((character i d).comp b.symm.toMonoidHom).ker
  c : SchreierWord i d ≃* F.X.π
  marked : MeridianBasis F.X F.u c
  project : ∀ w, p.π (c w) = b (decode i d w).val
  j : Emb F.X Λ.X
  inclusion : j.f = id
  onto : Surjective j.π
  l : FreeGroup (SheetLabel i d) ≃* Λ.X.π
  basis : MeridianBasis Λ.X Λ.u l
  after : ∀ x, ambientLift i d (l.symm (j.π x)) = ambientProjection i d (b.symm (p.π x))
  surgery : SurgeryLift D i d q F Λ

namespace BranchedLink

variable {ι : Type} [DecidableEq ι] {D : LinkData ι}
    {b : FreeGroup ι ≃* D.X.π} {i : ι} {d : ℕ} [NeZero d] (B : BranchedLink D b i d)

theorem hasBasis : B.Λ.HasBasis := ⟨B.l,B.basis⟩

theorem fullBasis : B.F.HasBasis := ⟨B.c,B.marked⟩

theorem kernel (x : B.F.X.π) :
    B.j.π x = 1 ↔ b.symm (B.p.π x) ∈ Subgroup.normalClosure {FreeGroup.of i ^ d} := by
  rw [← QuotientGroup.eq_one_iff]
  change B.j.π x = 1 ↔ ambientProjection i d (b.symm (B.p.π x)) = 1
  rw [← B.after,← map_one (ambientLift i d), (ambientLift_injective i d).eq_iff,
    ← map_one B.l.symm,B.l.symm.injective.eq_iff]

theorem sheet (x : B.F.X.π) (w : FreeGroup ι) (hw : character i d w = 1) (r : ZMod d)
    (hx : B.p.π x = b ((sheetLoop i d w hw r).val)) :
    B.j.π x = B.l (sheetClass i d w hw r) := by
  apply B.l.symm.injective
  apply ambientLift_injective i d
  rw [B.after,hx,MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]
  simp [sheetClass,ambientLift]
  rfl

end BranchedLink
end Brunnian
