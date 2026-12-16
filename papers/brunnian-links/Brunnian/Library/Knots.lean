module

public import Brunnian.Library.Handles
public import Brunnian.Background.Links
public import Brunnian.Background.Neighborhoods
public import Brunnian.Units.Main
public import Brunnian.Units.Meridian

/-!
# Surface neighborhoods, knot exteriors and the smooth inverse problem

The hypothesis on the abelianization of a knot complement has no specified
meridian. The boundary and all gluing identifications are derived below.
Neither of the topological four-dimensional classification theorems occurs
in the inverse criterion.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Library
open Set Function KnotUnits

structure Surfaces : Prop where
  normal : NormalSpheres
  tubes : TubularUniqueness cap belt

/-- Extension of a track in a smooth pair and smoothing a map of pairs
along a transverse seam. -/
structure Pairs : Prop where
  move : PairMotion
  paste : PairPaste

variable (g : Geometry) (s : Smoothing) (t : Surfaces)

theorem Geometry.meridians (g : Geometry)
    (a : AlexanderCharacter) : MeridianDuality :=
  MeridianDuality.of_character SphereTopology.sphere_two SphereTopology.sphere_four g.cut a

include t in
theorem Surfaces.links (r : SmoothReplacement) :
    LinkInputs :=
  standard_links SphereTopology.sphere_four t.normal r (TubularUniqueness.spheres t.tubes)

include g s in
theorem Geometry.units
    (u : TubularUniqueness cap belt) (p : Pairs) : UnitInputs :=
  ⟨⟨standard_round_inputs, SupportedExtension.relative g.extend, standard_paste s.germ,
    standard_absorb (TubularUniqueness.spheres u), products s.collar⟩,
   g.regroup s, p.move, p.paste,
   standard_neighborhoods g.disks (TubularUniqueness.spheres u), standard_sphere_disks g.disks⟩

end Brunnian.Library
