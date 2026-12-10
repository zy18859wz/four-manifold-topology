import EmbeddedSurfaces.Geometry.Statements
import Mathlib.GroupTheory.GroupAction.Basic

/-! Unoriented ambient-isotopy classes of embedded circles on an actual surface. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Labels
open Topology
variable (S : ClosedOriented 2)

/-- The image in the surface of a topologically embedded circle. Forgetting the
parametrization allows both directions of travel around the curve. -/
abbrev CircleImage := {A : Set S.carrier //
  ∃ c : C(Circle, S.carrier), IsEmbedding c ∧ Set.range c = A}

/-- Positive self-homeomorphisms take embedded circle images to embedded circle images. -/
def move (g : positive S) (a : CircleImage S) : CircleImage S :=
  ⟨g.val '' a.val, by
    obtain ⟨c, hc, he⟩ := a.property
    refine ⟨⟨g.val ∘ c, g.val.continuous.comp c.continuous⟩, g.val.isEmbedding.comp hc, ?_⟩
    change Set.range (g.val ∘ c) = g.val '' a.val
    rw [← he, Set.range_comp]⟩

theorem move_one (a : CircleImage S) : move S 1 a = a := by
  apply Subtype.ext
  exact Set.image_id _

theorem move_mul (g h : positive S) (a : CircleImage S) :
    move S (g*h) a = move S g (move S h a) := by
  apply Subtype.ext
  change _ = g.val '' h.val '' a.val
  rw [Set.image_image]
  rfl

/-- The orbit relation by isotopies starting at the identity in the surface. -/
def circleSetoid : Setoid (CircleImage S) where
  r a b := ∃ n ∈ isotopicToOne (positive S), move S n a = b
  iseqv := {
    refl := fun a => ⟨1, one_mem _, move_one S a⟩
    symm := by
      rintro a b ⟨n,hn,rfl⟩
      exact ⟨n⁻¹, inv_mem hn, by rw [← move_mul, inv_mul_cancel, move_one]⟩
    trans := by
      rintro a b c ⟨n,hn,rfl⟩ ⟨m,hm,rfl⟩
      exact ⟨m*n, mul_mem hm hn, move_mul ..⟩ }

/-- Ambient-isotopy classes of unoriented simple closed curves; this type also
contains inessential circles. -/
def CurveClass := Quotient (circleSetoid S)

def curveClass (a : CircleImage S) : CurveClass S := Quotient.mk _ a

theorem curveClass_eq_iff (a b : CircleImage S) :
    curveClass S a = curveClass S b ↔
    ∃ (I : Family (positive S)), I.atTime 0 = 1 ∧ move S (I.atTime 1) a = b := by
  change Quotient.mk (circleSetoid S) a = Quotient.mk _ b ↔ _
  rw [Quotient.eq]
  constructor
  · rintro ⟨n,⟨I,h0,h1⟩,hab⟩
    exact ⟨I,h0,h1 ▸ hab⟩
  · rintro ⟨I,h0,he⟩
    exact ⟨_,⟨I,h0,rfl⟩,he⟩

private def moveClass (g : positive S) : CurveClass S → CurveClass S :=
  Quotient.map (move S g) (by
    rintro a b ⟨n,hn,rfl⟩
    exact ⟨g*n*g⁻¹, (inferInstance : (isotopicToOne (positive S)).Normal).conj_mem n hn g, by
      rw [← move_mul, inv_mul_cancel_right, move_mul]⟩)

private def perm (g : positive S) : Equiv.Perm (CurveClass S) where
  toFun := moveClass S g
  invFun := moveClass S g⁻¹
  left_inv := by
    intro a
    induction a using Quotient.inductionOn with | _ a =>
      exact congrArg (curveClass S) (by rw [← move_mul,inv_mul_cancel,move_one])
  right_inv := by
    intro a
    induction a using Quotient.inductionOn with | _ a =>
      exact congrArg (curveClass S) (by rw [← move_mul,mul_inv_cancel,move_one])

private def actionHom : positive S →* Equiv.Perm (CurveClass S) where
  toFun := perm S
  map_one' := by ext a; induction a using Quotient.inductionOn with | _ a => exact congrArg (curveClass S) (move_one S a)
  map_mul' g h := by ext a; induction a using Quotient.inductionOn with | _ a => exact congrArg (curveClass S) (move_mul S g h a)

/-- The actual surface mapping class group acts on unoriented isotopy classes. -/
def permutation : MappingClass S →* Equiv.Perm (CurveClass S) :=
  QuotientGroup.lift _ (actionHom S) (by
    intro g hg
    apply Equiv.ext
    intro a
    induction a using Quotient.inductionOn with | _ a =>
      apply Quotient.sound
      exact ⟨g⁻¹, inv_mem hg, by rw [← move_mul, inv_mul_cancel,move_one]⟩)

instance : MulAction (MappingClass S) (CurveClass S) := MulAction.compHom _ (permutation S)

@[simp] theorem class_smul (g : positive S) (a : CircleImage S) :
    (QuotientGroup.mk g : MappingClass S) • curveClass S a = curveClass S (move S g a) := rfl

/-- Nonseparating means that the topological complement of a representative
is connected. -/
def Nonseparating (d : CurveClass S) : Prop :=
  ∃ a : CircleImage S, curveClass S a = d ∧ IsConnected a.valᶜ

/-- Representatives can be chosen with exactly n intersection points. -/
def MeetIn (c d : CurveClass S) (n : ℕ) : Prop :=
  ∃ a b : CircleImage S, curveClass S a = c ∧ curveClass S b = d ∧
    (a.val ∩ b.val).Finite ∧ (a.val ∩ b.val).ncard = n

/-- Geometric intersection number one, specified by minimal cardinality
among all representatives. -/
def MeetOnce (c d : CurveClass S) : Prop := MeetIn S c d 1 ∧ ¬ MeetIn S c d 0

end EmbeddedSurfaces.Geometry.Labels
