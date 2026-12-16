module

public import Brunnian.Geometry.SphereTopology
public import Brunnian.Background.AffineSigns
public import Brunnian.Background.Circles
public import Brunnian.Background.Extension
public import Brunnian.Background.Free
public import Brunnian.Background.Morse
public import Brunnian.Background.Surgery
public import Brunnian.Branched.Classify
public import Brunnian.Collar.Main
public import Brunnian.Realization.Main

/-!
# From the classical inputs to the handle and covering arguments

These are the outside hypotheses for Section 2 up to the inverse problem.
The constructors below discharge the more specialized internal interfaces.
In particular the realization on a connected sum with an arbitrary simply
connected summand, the cover of a double and the two prescribed product
holes are all internal results.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Library
open Set Function

/-- General position, gluing and tubular uniqueness for circle cores.
Simple connectivity of the coordinate spheres is proved separately. -/
structure Geometry : Prop where
  vk : CollaredVanKampen
  replace : SmoothReplacement
  disks : Disks.Parametrized
  trans : Curve.RelativeTransversality
  extend : SupportedExtension
  tubes : TubularUniqueness handle (sphere 1)

/-- Smooth collars and extension over a single solid handle. -/
structure Smoothing : Prop where
  germ : SupportedBoundaryGerm
  collar : SmoothCollars
  handle : HandleExtension

/-- Background for the doubles of orientable one-handlebodies. -/
structure Doubles : Prop where
  groups : OneHandlebodyGroups
  calculus : HandleCalculus
  heights : StandardHeights

/-- The remaining covering and circle inputs. -/
structure Lifting : Prop where
  whitney : Classifying.Whitney
  hall : HallCyclic
  circles : CircleNeighborhoods

variable (g : Geometry) (s : Smoothing) (d : Doubles) (l : Lifting)

theorem products (c : SmoothCollars) : ProductInputs :=
  standard_products SphereTopology.sphere_two SphereTopology.sphere_three (standard_interior_collar c)

include g in
theorem Geometry.motion : CompactTubeMotion :=
  standard_motion g.trans (SupportedExtension.isotopy g.extend) g.tubes

include g in
theorem Geometry.cut : ExcisionInputs := standard_excision g.vk

include g in
theorem Geometry.surgery : SurgeryInputs :=
  standard_surgery SphereTopology.sphere_two g.cut (standard_surgery_existence g.replace)

include g in
theorem Geometry.sums : Basis.SumGroups := standard_sum_groups SphereTopology.sphere_three g.cut

include g in
theorem Geometry.partner (c : SmoothCollars) : PartnerInputs :=
  ⟨standard_handle SphereTopology.sphere_two, openInteriors, g.cut, standard_filling g.replace,
   CompactTubeMotion.tubes g.motion (standard_handle SphereTopology.sphere_two) (products c) standard_circle,
   standard_product_collar c (Marked.standard_ordered_balls g.disks)⟩

include g s in
theorem Geometry.regroup : RegroupingInputs :=
  ⟨g.partner s.collar, s.handle, standard_gluing s.germ,
    standard_collar_germ (standard_boundary_germ s.germ)⟩

include d in
theorem Doubles.morse (r : SmoothReplacement) (b : SupportedBoundaryGerm) : MorseInputs :=
  standard_morse d.calculus d.heights (standard_paste b) r

include g d in
theorem Geometry.position (b : SupportedBoundaryGerm) : Basis.PositionInputs :=
  ⟨standard_product_model SphereTopology.sphere_three, g.sums,
   Basis.offTubes (standard_handle SphereTopology.sphere_two) (Disks.standard_ball_motion g.disks),
   standard_realization d.groups g.disks g.cut g.replace b (d.morse g.replace b) g.sums,
   CompactTubeMotion.sums g.motion⟩

include g d in
theorem Geometry.basis (b : SupportedBoundaryGerm) : BasisInputs :=
  ⟨g.position d b,
   ⟨standard_shapes, standard_round_model SphereTopology.sphere_four, standard_cut, standard_attachment b,
    standard_puncture (standard_sphere_disks g.disks), standard_thin,
    Disks.standard_ball_motion g.disks⟩,
   g.surgery, standard_closed_surgery⟩

include g d l in
theorem Geometry.lifts (b : SupportedBoundaryGerm) (c : SmoothCollars) : LiftInputs :=
  ⟨products c, Classifying.coverInputs l.whitney, l.hall, standard_free g.sums SphereTopology.sphere_three SphereTopology.sphere_four,
   d.morse g.replace b, g.cut, standard_dimension (d.morse g.replace b),
   standard_realize g.trans l.circles, g.surgery, standard_closed_surgery⟩

include g s d l in
theorem Geometry.essential : EssentialInputs :=
  ⟨g.lifts d l s.germ s.collar, g.basis d s.germ, g.regroup s⟩

end Brunnian.Library
