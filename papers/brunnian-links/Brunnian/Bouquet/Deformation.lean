module

public import Brunnian.Bouquet.Rise
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.LocallyFinite

/-!
# A strong deformation retraction of the complement

A finite closed cover by strips glues the individual motions. The
result retracts the whole open complement onto the union of the
compactified axis and the separating spheres, relative to that union.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Topology Filter ContinuousMap
open scoped OnePoint unitInterval

variable {n m : ℕ} {i : Fin m} {z : OnePoint (Space n)}

def motion (hm : 0 < m) (w : I × OnePoint (Space n)) : OnePoint (Space n) :=
  rise (strip_cover hm w.2).choose w

theorem motion_eq (hm : 0 < m) (t : I) (h : z ∈ strip n i) :
    motion hm (t,z) = rise i (t,z) :=
  rise_agree (strip_cover hm z).choose_spec h t

theorem motion_maps (hm : 0 < m) (t : I) (h : z ∈ outside n m) :
    motion hm (t,z) ∈ outside n m :=
  rise_outside (strip_cover hm z).choose_spec h t

theorem motion_end (hm : 0 < m) (z : OnePoint (Space n)) :
    motion hm (1,z) ∈ skeleton n m :=
  rise_end (strip_cover hm z).choose_spec

theorem motion_fixed (hm : 0 < m) (t : I) (h : z ∈ skeleton n m) :
    motion hm (t,z) = z :=
  rise_fixed (strip_cover hm z).choose_spec h t

@[simp] theorem motion_start (hm : 0 < m) (z : OnePoint (Space n)) :
    motion hm (0,z) = z :=
  rise_start _ _

theorem motion_continuous (hm : 0 < m) :
    Continuous (fun w : I × ↥(outside n m) => motion hm (w.1,w.2.val)) := by
  let U (i : Fin m) : Set (I × ↥(outside n m)) := {w | w.2.val ∈ strip n i}
  apply (locallyFinite_of_finite U).continuous
  · exact eq_univ_of_forall fun w => mem_iUnion.mpr (strip_cover hm w.2.val)
  · exact fun i => (strip_closed n i).preimage (continuous_subtype_val.comp continuous_snd)
  intro i
  have h : Continuous (fun w : I × ↥(outside n m) => rise i (w.1,w.2.val)) :=
    continuous_iff_continuousAt.mpr fun w =>
      (continuousAt_rise i w.1 w.2.property).comp (x := w)
        (f := fun x : I × ↥(outside n m) => (x.1,x.2.val))
        (continuousAt_fst.prodMk (continuousAt_subtype_val.comp continuousAt_snd))
  exact h.continuousOn.congr fun w hw => motion_eq hm w.1 hw

def skeletonIncl (n m : ℕ) : C(↥(skeleton n m),↥(outside n m)) :=
  ⟨Set.inclusion (skeleton_subset n m),continuous_inclusion _⟩

def retract (n : ℕ) (hm : 0 < m) : C(↥(outside n m),↥(skeleton n m)) :=
  ⟨fun z => ⟨motion hm (1,z.val),motion_end hm z.val⟩,
    ((motion_continuous hm).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem leftInverse (n : ℕ) (hm : 0 < m) :
    Function.LeftInverse (retract n hm) (skeletonIncl n m) :=
  fun z => Subtype.ext (motion_fixed hm 1 z.property)

def deform (n : ℕ) (hm : 0 < m) :
    (ContinuousMap.id ↥(outside n m)).Homotopy ((skeletonIncl n m).comp (retract n hm)) where
  toContinuousMap :=
    ⟨fun w => ⟨motion hm (w.1,w.2.val),motion_maps hm w.1 w.2.property⟩,
      (motion_continuous hm).subtype_mk _⟩
  map_zero_left z := Subtype.ext (motion_start hm z.val)
  map_one_left _ := rfl

theorem deform_relative (hm : 0 < m) (t : I) (x : ↥(skeleton n m)) :
    deform n hm (t,skeletonIncl n m x) = skeletonIncl n m x :=
  Subtype.ext (motion_fixed hm t x.property)

def retractEquiv (n : ℕ) (hm : 0 < m) : ↥(outside n m) ≃ₕ ↥(skeleton n m) where
  toFun := retract n hm
  invFun := skeletonIncl n m
  left_inv := ⟨(deform n hm).symm⟩
  right_inv := by
    have h : (retract n hm).comp (skeletonIncl n m) = ContinuousMap.id ↥(skeleton n m) :=
      ContinuousMap.ext (leftInverse n hm)
    rw [h]

end Brunnian.Bouquet
