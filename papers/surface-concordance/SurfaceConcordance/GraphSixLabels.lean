import SurfaceConcordance.GraphSixTransport
import SurfaceConcordance.GraphSixAnnuli

/-! The old core labels are nonzero, self-dual and pairwise distinct in
the image subgroup of each actual embedding, with the access paths along
the extending annuli, before stabilizing or moving the bands. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ}

def sheetTrace (hd : 0 < d) : oldCircle.Homotopy ((inclusion d).comp (sheetCircle d)) where
  toContinuousMap := includeQ.comp (straight hd)
  map_zero_left u := congrArg includeQ (straight_start hd u)
  map_one_left u := straight_end hd u

def torusTrace : oldCircle.Homotopy (torusMap.comp torusCircle) where
  toContinuousMap := includeQ.comp elbow
  map_zero_left u := congrArg includeQ (elbow_start u)
  map_one_left u := elbow_end u

def sheetGroup (hd : 0 < d) : Subgroup (FundamentalGroup N baseN) :=
  surfaceImage (inclusion d) (sheetCircle d 0) (accessPath (sheetTrace hd))

def torusGroup : Subgroup (FundamentalGroup N baseN) :=
  surfaceImage torusMap (torusCircle 0) (accessPath torusTrace)

theorem sheetGroup_kernel (hd : 0 < d) : sheetGroup hd ≤ detector.ker :=
  window_subgroup (accessPath (sheetTrace hd)) (fun t => .inl ⟨straight hd (t,0),rfl⟩)
    (fun z => interior_subset (window_open_near hd z.property))

theorem torusGroup_kernel : torusGroup ≤ detector.ker :=
  window_subgroup (accessPath torusTrace) (fun t => .inl ⟨elbow (t,0),rfl⟩)
    (fun z => .inr ⟨((Concat.mid,z.1),z.2),rfl⟩)

theorem sheetGroup_boundary (hd : 0 < d) : boundaryN ∈ sheetGroup hd := old_mem (sheetTrace hd)
theorem torusGroup_boundary : boundaryN ∈ torusGroup := old_mem torusTrace

theorem actual_coordinates {H : Subgroup (FundamentalGroup N baseN)}
    (ker : H ≤ detector.ker) (mem : boundaryN ∈ H) :
    (∀ n : ℤ, coreN n ^ 2 ∈ H ∧
      reverseLabel H (label H (coreN n)) = label H (coreN n) ∧
      label H (coreN n) ≠ label H 1) ∧
    Function.Injective (fun n : ℤ => label H (coreN n)) := by
  constructor
  · intro n
    have sq : coreN n ^ 2 ∈ H := by rw [coreN_squared]; exact mem
    refine ⟨sq,selfDual_of_square_mem H _ sq,?_⟩
    intro e
    have a := GraphGroup.image_eq_of_label_eq detector ker e
    rw [detector_core,map_one,DihedralGroup.one_def] at a
    contradiction
  · intro i j e
    have a := GraphGroup.image_eq_of_label_eq detector ker e
    rw [detector_core,detector_core] at a
    exact neg_injective (DihedralGroup.sr.inj a)

theorem sheet_labels (hd : 0 < d) :
    (∀ n : ℤ, coreN n ^ 2 ∈ sheetGroup hd ∧
      reverseLabel (sheetGroup hd) (label (sheetGroup hd) (coreN n)) =
        label (sheetGroup hd) (coreN n) ∧
      label (sheetGroup hd) (coreN n) ≠ label (sheetGroup hd) 1) ∧
    Function.Injective (fun n : ℤ => label (sheetGroup hd) (coreN n)) :=
  actual_coordinates (sheetGroup_kernel hd) (sheetGroup_boundary hd)

theorem torus_labels :
    (∀ n : ℤ, coreN n ^ 2 ∈ torusGroup ∧
      reverseLabel torusGroup (label torusGroup (coreN n)) = label torusGroup (coreN n) ∧
      label torusGroup (coreN n) ≠ label torusGroup 1) ∧
    Function.Injective (fun n : ℤ => label torusGroup (coreN n)) :=
  actual_coordinates torusGroup_kernel torusGroup_boundary

end SurfaceConcordance.GraphBuild.Cyclic
