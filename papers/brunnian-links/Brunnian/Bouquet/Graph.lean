module

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Attaching finitely many intervals to a compact space

The data allow loops and repeated endpoints. A wedge with circles is
realized concretely as the union of coordinate axes in a product.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Function unitInterval Topology

structure Graph (ι X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  incl : C(X,Y)
  inj : Injective incl
  arc : ι → C(I,Y)
  src : ι → X
  dst : ι → X
  lo : ∀ i, arc i 0 = incl (src i)
  hi : ∀ i, arc i 1 = incl (dst i)
  away : ∀ i (t : I), t ≠ 0 → t ≠ 1 → arc i t ∉ range incl
  unique : ∀ i j (s t : I), s ≠ 0 → s ≠ 1 → t ≠ 0 → t ≠ 1 →
    arc i s = arc j t → i = j ∧ s = t
  cover : ∀ y, y ∈ range incl ∨ ∃ i t, arc i t = y

variable {X : Type} [TopologicalSpace X]

/-- X joined at x to the basepoint 1 of each coordinate circle. -/
abbrev Wedge (x : X) (ι : Type) :=
  {p : X × (ι → Circle) // p.2 = (fun _ => 1) ∨
    p.1 = x ∧ ∃ i, ∀ j, j ≠ i → p.2 j = 1}

namespace Wedge
open scoped Classical
variable (x : X)

def base (ι : Type) : C(X,Wedge x ι) :=
  ⟨fun y => ⟨(y,fun _ => 1),Or.inl rfl⟩,(continuous_id.prodMk continuous_const).subtype_mk _⟩

variable {ι : Type}

def loop (i : ι) : C(Circle,Wedge x ι) := by
  let f (c : Circle) (j : ι) := if j = i then c else 1
  have h : Continuous f := by
    apply continuous_pi
    intro j
    unfold f
    split_ifs <;> fun_prop
  exact ⟨fun c => ⟨(x,f c),Or.inr ⟨rfl,i,fun _ n => ite_eq_right n⟩⟩,
    (continuous_const.prodMk h).subtype_mk _⟩

@[simp] theorem base_val (y : X) : (base x ι y).val = (y,fun _ => 1) := rfl

@[simp] theorem loop_val (i : ι) (c : Circle) :
    (loop x i c).val = (x,fun j => if j = i then c else 1) := rfl

@[simp] theorem loop_self (i : ι) (c : Circle) : (loop x i c).val.2 i = c := by
  simp

theorem loop_other {i j : ι} (n : j ≠ i) (c : Circle) : (loop x i c).val.2 j = 1 := by
  simp [n]

@[simp] theorem loop_one (i : ι) : loop x i 1 = base x ι x := by
  apply Subtype.ext
  simp

theorem base_injective (ι : Type) : Injective (base x ι) :=
  fun _ _ e => congrArg (fun z : Wedge x ι => z.val.1) e

theorem loop_injective (i : ι) : Injective (loop x i) := by
  intro a b h
  exact (loop_self x i a).symm.trans ((congrArg (fun z : Wedge x ι => z.val.2 i) h).trans
    (loop_self x i b))

theorem cover (z : Wedge x ι) :
    z ∈ range (base x ι) ∨ ∃ i c, loop x i c = z := by
  rcases z.property with h|⟨h,i,r⟩
  · exact Or.inl ⟨z.val.1,Subtype.ext (Prod.ext rfl h.symm)⟩
  right
  refine ⟨i,z.val.2 i,Subtype.ext (Prod.ext h.symm ?_)⟩
  funext j
  by_cases a : j = i
  · subst j; exact loop_self _ _ _
  exact (loop_other x a _).trans (r j a).symm

end Wedge
end Brunnian.Bouquet
