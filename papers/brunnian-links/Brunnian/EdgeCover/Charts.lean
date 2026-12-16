module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# A discrete covering from two overlapping frames

A function on the overlap, constant on some neighborhood of each of
its points, specifies the change of frame by left multiplication.
For bookkeeping the function is given on the whole space and is
normalized to one off the second open set.
-/

@[expose] public section
noncomputable section
namespace Brunnian.EdgeCover
open Set Function Topology Filter

structure Charts (X G : Type) [TopologicalSpace X] [Group G] where
  A : Set X
  B : Set X
  openA : IsOpen A
  openB : IsOpen B
  cover : ∀ x, x ∈ A ∨ x ∈ B
  tag : X → G
  off : ∀ x, x ∉ B → tag x = 1
  change : ∀ x, x ∈ A → x ∈ B → ∀ᶠ y in 𝓝 x, tag y = tag x

namespace Charts
variable {X G : Type} [TopologicalSpace X] [Group G] (D : Charts X G)

def patch : Bool → Set X
  | false => D.A
  | true => D.B

def frame : Bool → X → G
  | false => D.tag
  | true => fun _ => 1

open scoped Classical in
def active (x : X) : Bool := if x ∈ D.B then true else false

theorem active_mem (x : X) : x ∈ D.patch (D.active x) := by
  unfold active
  split
  next h => exact h
  next h => exact (D.cover x).resolve_right h

@[simp] theorem active_frame (x : X) : D.frame (D.active x) x = 1 := by
  unfold active
  split
  next => rfl
  next h => exact D.off x h

def transition (i j : Bool) (x : X) := D.frame j x * (D.frame i x)⁻¹

theorem transition_constant {i j : Bool} {x : X} (hx : x ∈ D.patch i ∩ D.patch j) :
    ∀ᶠ y in 𝓝 x, D.transition i j y = D.transition i j x := by
  cases i <;> cases j
  · simp [transition]
  · filter_upwards [D.change x hx.1 hx.2] with y hy
    simp [transition,frame,hy]
  · filter_upwards [D.change x hx.2 hx.1] with y hy
    simp [transition,frame,hy]
  · simp [transition]

variable [TopologicalSpace G] [DiscreteTopology G]

def bundle : FiberBundleCore Bool X G where
  baseSet := D.patch
  isOpen_baseSet := by rintro (_|_); exact D.openA; exact D.openB
  indexAt := D.active
  mem_baseSet_at := D.active_mem
  coordChange i j x g := D.transition i j x * g
  coordChange_self i x _ g := by simp [transition]
  coordChange_comp i j k x _ g := by simp [transition,mul_assoc]
  continuousOn_coordChange i j := by
    intro p hp
    have h : ∀ᶠ q in 𝓝 p, D.transition i j q.1 = D.transition i j p.1 :=
      continuousAt_fst.eventually (D.transition_constant hp.1)
    have c : Continuous (fun q : G => D.transition i j p.1 * q) := continuous_of_discreteTopology
    apply ContinuousAt.continuousWithinAt
    refine (c.comp continuous_snd).continuousAt.congr ?_
    filter_upwards [h] with q hq
    simp only [comp_apply,hq]

abbrev Total := D.bundle.TotalSpace

def point (x : X) (g : G) : D.Total := ⟨x,g⟩

def index (v : D.Total) : G := v.snd

theorem covers : IsCoveringMap D.bundle.proj := FiberBundle.isCoveringMap

theorem chart (i : Bool) (z : D.Total) :
    D.bundle.localTriv i z = (z.proj,D.frame i z.proj * D.index z) := by
  rw [FiberBundleCore.localTriv_apply]
  change (z.proj,D.transition (D.active z.proj) i z.proj * D.index z) = _
  rw [transition,active_frame,inv_one,mul_one]

end Charts
end Brunnian.EdgeCover
