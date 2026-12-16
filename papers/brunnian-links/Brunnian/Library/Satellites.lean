module

public import Brunnian.Library.Knots
public import Brunnian.Collar.Extension
public import Brunnian.Background.Spectrum

/-!
# From classical inputs to the satellite and spectrum arguments

Recognition uses smooth data alone. A separate result builds the inputs for
Proposition 3.2 without using Hall's theorem, realization on the doubles or
the covering construction. The actual knot hypothesis (1.1) enters only
at the statements that use a companion with nonstandard complement.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Library
open Set Function KnotUnits

/-- Circle-valued classification and the two topological four-dimensional
theorems used for a knot with infinite cyclic complement group. -/
structure Rigidity : Prop where
  maps : CircleMaps
  unknot : FQUnknot
  relative : FQRigidity

variable (g : Geometry) (s : Smoothing) (d : Doubles) (l : Lifting) (t : Surfaces)
    (r : Rigidity)

include g s d t in
theorem Geometry.recognition : RecognitionInputs :=
  ⟨g.basis d s.germ, d.morse g.replace s.germ, t.links g.replace, standard_handle SphereTopology.sphere_two,
   standard_link_shapes (Disks.standard_disks_move g.disks), TubularUniqueness.spheres t.tubes,
   s.handle, standard_paste s.germ, products s.collar⟩

include g t in
theorem Geometry.axes (c : SmoothCollars) : AxisInputs :=
  ⟨⟨t.links g.replace, standard_handle SphereTopology.sphere_two, standard_link_shapes (Disks.standard_disks_move g.disks)⟩,
    products c, CompactTubeMotion.motion g.motion (standard_handle SphereTopology.sphere_two)⟩

include g r in
theorem Geometry.topological (c : SmoothCollars) :
    TopologicalInputs :=
  ⟨standard_handle SphereTopology.sphere_two, g.cut, r.maps, standard_boundary_hep c, r.unknot, r.relative⟩

include g t r in
theorem Geometry.satellites (c : SmoothCollars)
    (e : HandleExtension) : SatelliteInputs :=
  ⟨g.axes t c, g.surgery, g.cut, g.topological r c, standard_round_inputs,
   standard_sphere_disks g.disks, Disks.standard_disks_move g.disks, e⟩

include g d t in
theorem Geometry.avoidance (b : SupportedBoundaryGerm) (c : CircleNeighborhoods) :
    AvoidanceInputs :=
  ⟨t.links g.replace, standard_link_shapes (Disks.standard_disks_move g.disks),
   standard_shapes.diskMan, standard_dimension (d.morse g.replace b), standard_realize g.trans c,
   g.motion, standard_thin⟩

include g s d l t r in
theorem Geometry.theoremA : TheoremAInputs :=
  ⟨g.essential s d l, g.recognition s d t, g.satellites t r s.collar s.handle,
   g.avoidance d t s.germ l.circles⟩

include g s d l t r in
theorem Geometry.spectrum : SpectrumInputs :=
  standard_spectrum (g.theoremA s d l t r) SphereTopology.sphere_two s.germ

end Brunnian.Library
