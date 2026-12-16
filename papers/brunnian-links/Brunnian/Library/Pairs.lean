module

public import Brunnian.Library.Knots
public import Brunnian.Pairs.Motion

/-!
# Smooth pairs in the inverse criterion

Use the marked versions of collar uniqueness and isotopy extension.
The ordinary versions follow by taking the marked subset empty.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Library
open KnotUnits

structure PairGeometry : Prop where
  vk : CollaredVanKampen
  replace : SmoothReplacement
  disks : Disks.Parametrized
  trans : Curve.RelativeTransversality
  extend : SupportedMarkedIsotopyExtension
  tubes : TubularUniqueness handle (sphere 1)
  germ : SupportedPairGerm
  collar : SmoothCollars
  handle : HandleExtension

theorem PairGeometry.base (p : PairGeometry) : Geometry :=
  ⟨p.vk,p.replace,p.disks,p.trans,
    SupportedIsotopyExtension.interior (SupportedMarkedIsotopyExtension.plain p.extend),p.tubes⟩

theorem PairGeometry.smoothing (p : PairGeometry) : Smoothing :=
  ⟨SupportedPairGerm.plain p.germ,p.collar,p.handle⟩

theorem PairGeometry.units (p : PairGeometry)
    (u : TubularUniqueness cap belt) : UnitInputs :=
  p.base.units p.smoothing u ⟨standard_pair_motion p.extend,standard_pair_paste p.germ⟩

end Brunnian.Library
