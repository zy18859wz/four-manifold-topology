import VIIIHyperbolicIndex
import VIIICovolume
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Hyperbolic knot exteriors as actual quotients of upper half three-space.
The metric and volume tests use the upper half-space coordinate formulas. -/
noncomputable section
open Set Function Topology MeasureTheory OAI.AlgebraicTopology.VanKampen
open scoped ENNReal Pointwise
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian

abbrev Coordinates := Fin 3 → ℝ
abbrev Upper := {x : Coordinates // 0 < x 2}

/-- The standard upper-half-space formula for cosh of hyperbolic distance. -/
def coshDistance (p q : Upper) : ℝ :=
  1 + (∑ i, (p.val i - q.val i)^2) / (2 * p.val 2 * q.val 2)

/-- Hyperbolic volume is coordinate Lebesgue measure with density height⁻³. -/
def hyperbolicVolume : Measure Upper :=
  ((volume : Measure Coordinates).comap (Subtype.val : Upper → Coordinates)).withDensity
    (fun p=>ENNReal.ofReal ((p.val 2)^3)⁻¹)

private def extended (u : Upper ≃ₜ Upper) (p : Coordinates) : Coordinates :=
  if hp : 0<p 2 then (u ⟨p,hp⟩).val else 0

/-- Positivity is computed on the open set of the upper half-space, with
the usual ordered real coordinates. -/
def IsPositive (u : Upper ≃ₜ Upper) : Prop :=
  ∀ p : Upper, ∃ D : Coordinates →L[ℝ] Coordinates,
    HasFDerivWithinAt (extended u) D {x : Coordinates | 0<x 2} p.val ∧ 0 < D.toLinearMap.det

variable {G : Type} [Group G]

abbrev action (r : G →* (Upper ≃ₜ Upper)) : MulAction G Upper := MulAction.compHom Upper r

def domain (r : G →* (Upper ≃ₜ Upper)) : Prop :=
  letI := action r
  HasFundamentalDomain G Upper hyperbolicVolume

def coVolume (r : G →* (Upper ≃ₜ Upper)) : ℝ≥0∞ :=
  letI := action r
  covolume G Upper hyperbolicVolume

def orbitRelation (r : G →* (Upper ≃ₜ Upper)) : Setoid Upper :=
  letI := action r
  MulAction.orbitRel G Upper

/-- The topology of the orbit space is the quotient topology. -/
abbrev Orbit (r : G →* (Upper ≃ₜ Upper)) := Quotient (orbitRelation r)

/-- A torsion-free finite-volume lattice acting on the specified H³.
Compact-set proper discontinuity and freeness are imposed on this action.
Positive determinant is required for the deck transformations. -/
structure Lattice (G : Type) [Group G] where
  rho : G →* (Upper ≃ₜ Upper)
  countable : Countable G
  torsionFree : IsMulTorsionFree G
  isometry : ∀ g p q, coshDistance (rho g p) (rho g q) = coshDistance p q
  oriented : ∀ g, IsPositive (rho g)
  preserves : ∀ g, MeasurePreserving (rho g) hyperbolicVolume hyperbolicVolume
  free : ∀ g p, rho g p=p → g=1
  proper : ∀ C : Set Upper, IsCompact C → Set.Finite {g : G | ∃ x ∈ C, rho g x ∈ C}
  hasDomain : domain rho
  positive : 0 < coVolume rho
  finite : coVolume rho ≠ ⊤

namespace Lattice

theorem faithful (A : Lattice G) : Injective A.rho := by
  apply (injective_iff_map_eq_one _).mpr
  intro k hk
  let p : Upper:=⟨fun _=>1,one_pos⟩
  exact A.free k p (by rw [hk]; rfl)

private theorem measurable (A : Lattice G) : letI := action A.rho; MeasurableConstSMul G Upper :=
  letI := action A.rho
  ⟨fun g=>(A.rho g).continuous.measurable⟩

private theorem invariant (A : Lattice G) : letI := action A.rho; SMulInvariantMeasure G Upper hyperbolicVolume :=
  letI := action A.rho
  ⟨fun g _ h=>(A.preserves g).measure_preimage h.nullMeasurableSet⟩

/-- Changing group and space coordinates by an equivariant volume-preserving
homeomorphism preserves the actual covolume. -/
theorem coVolume_eq {H : Type} [Group H] (A : Lattice G) (B : Lattice H)
    (e : G ≃* H) (u : Upper ≃ₜ Upper) (hm : MeasurePreserving u hyperbolicVolume hyperbolicVolume)
    (equivariant : ∀ g p,u (A.rho g p)=B.rho (e g) (u p)) : coVolume A.rho=coVolume B.rho := by
  letI := action A.rho
  letI := action B.rho
  letI := A.countable
  letI := B.countable
  letI := A.measurable
  letI := B.measurable
  letI := A.invariant
  letI := B.invariant
  obtain ⟨s,hs⟩:=B.hasDomain.ExistsIsFundamentalDomain
  have h : IsFundamentalDomain G (u ⁻¹' s) hyperbolicVolume := hs.preimage_of_equiv
    hm.quasiMeasurePreserving e.symm.bijective (fun g p=>by
      change u (A.rho (e.symm g) p)=B.rho g (u p)
      simpa using equivariant (e.symm g) p)
  exact (h.covolume_eq_volume _).trans ((hm.measure_preimage hs.nullMeasurableSet).trans (hs.covolume_eq_volume _).symm)

theorem subgroup_volume (A : Lattice G) (H : Subgroup G) [H.FiniteIndex] :
    domain (A.rho.comp H.subtype) ∧ coVolume (A.rho.comp H.subtype)=(H.index:ℝ≥0∞)*coVolume A.rho := by
  letI := action A.rho
  letI := A.countable
  letI := A.measurable
  letI := A.invariant
  letI : HasFundamentalDomain G Upper hyperbolicVolume := A.hasDomain
  exact LatticeMeasure.finite_index H hyperbolicVolume

/-- An arbitrary finite-index subgroup acts via the restriction of the same
concrete isometries. No normality assumption is made. -/
def restrict (A : Lattice G) (H : Subgroup G) [H.FiniteIndex] : Lattice H where
  rho := A.rho.comp H.subtype
  countable := by let := A.countable; infer_instance
  torsionFree := by let := A.torsionFree; infer_instance
  isometry h := A.isometry h.val
  oriented h := A.oriented h.val
  preserves h := A.preserves h.val
  free g p eqn := Subtype.ext (A.free g.val p eqn)
  proper C hC := (A.proper C hC).preimage (f:=Subtype.val) Subtype.val_injective.injOn
  hasDomain := (A.subgroup_volume H).1
  positive := by rw [(A.subgroup_volume H).2]; exact ENNReal.mul_pos (by exact_mod_cast H.index_ne_zero) A.positive.ne'
  finite := by rw [(A.subgroup_volume H).2]; exact ENNReal.mul_ne_top (by simp) A.finite

end Lattice

/-- Finite-volume Mostow–Prasad rigidity in upper-half-space coordinates.
A conjugating isometry can reverse orientation. The measured isometry
identifies the two actual hyperbolic volume measures. -/
def Mostow : Prop :=
  ∀ (G H : Type) [Group G] [Group H] (A : Lattice G) (B : Lattice H) (e : G ≃* H),
    ∃ u : Upper ≃ₜ Upper, (∀ p q,coshDistance (u p) (u q)=coshDistance p q) ∧
      MeasurePreserving u hyperbolicVolume hyperbolicVolume ∧
      ∀ g p,u (A.rho g p)=B.rho (e g) (u p)

structure Model (K : ClassicalKnot) where
  base : OpenComplement K.val
  lattice : Lattice (Loops (OpenComplement K.val) base)
  exterior : Orbit lattice.rho ≃ₜ OpenComplement K.val

/-- A knot is hyperbolic when its actual open exterior is a marked
finite-volume quotient of the standard hyperbolic upper half-space. -/
def Hyperbolic (K : ClassicalKnot) : Prop := Nonempty (Model K)

open Classical in
/-- The selected geometric covolume for a hyperbolic knot and zero otherwise.
Independence of the quotient model follows from finite-volume rigidity. -/
def knotVolume (K : ClassicalKnot) : ℝ := if h : Hyperbolic K then (coVolume h.some.lattice.rho).toReal else 0

end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Lattice.faithful
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Lattice.coVolume_eq
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Lattice.subgroup_volume
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.Lattice.restrict
