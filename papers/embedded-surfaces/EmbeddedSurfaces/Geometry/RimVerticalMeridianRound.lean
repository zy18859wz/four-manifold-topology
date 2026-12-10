import EmbeddedSurfaces.Geometry.RimVerticalMeridianPropagation
import EmbeddedSurfaces.Geometry.SeedDiskInitialMark

/-! Comparison of the signed round tube meridian and the signed meridian
of a disk chart, with arbitrary paths to the common basepoint. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.VerticalMeridian
open RimIncidence RoofStep DisjointMeridian

/-- An abelian character evaluates freely homotopic circles equally, for
any two whiskers from a common basepoint. -/
theorem homotopic_value {Y : Type} [TopologicalSpace Y] {B : Type*} [CommGroup B]
    {f g : C(Circle,Y)} {x : Y} (χ : Loops Y x →* B)
    (a : Path x (f 1)) (b : Path x (g 1)) (h : f.Homotopic g) :
    χ (rebase a (meridian f 1)) = χ (rebase b (meridian g 1)) := by
  have e := free_value h.some (a.symm.trans b) (χ.comp (rebase a).toMonoidHom)
  have cancel (v : Loops Y (g 1)) : rebase a (rebase (a.symm.trans b) v) = rebase b v := by
    apply toPathClass_injective
    simp [rebase,atStart,Path.Homotopic.Quotient.trans_assoc]
  exact e.symm.trans (congrArg χ (cancel _))

open Seed Seed.DiskChart Seed.DiskMeridian
variable {g : ℕ} (i : Fin g) {d : ℝ} (hd : 0<d) (x : surface g)

private theorem affine_at (b : Path (affine i d hd 1) (Tube.affineFiber x 1)) :
    rebase b (meridian (Tube.affineFiber x) 1)=meridian (affine i d hd) 1 := by
  let m := affine i d hd
  let H := homotopy i d hd
  let a := Tube.angular (g:=g)
  let y := m 1
  have hin : Injective (onLoops a y) := by
    let E : HomotopyEquiv Circle Circle := ⟨a.comp m,.id _,⟨H⟩,⟨H⟩⟩
    intro v w eqn
    obtain ⟨v,rfl⟩ := (affineEquiv i d hd 1).surjective v
    obtain ⟨w,rfl⟩ := (affineEquiv i d hd 1).surjective w
    apply congrArg
    apply (loopEquiv E 1).injective
    exact (onLoops_comp m a 1 v).trans (eqn.trans (onLoops_comp m a 1 w).symm)
  apply hin
  rw [rebase_naturality]
  have comp (f : C(Circle,Complement.Affine g)) : onLoops a (f 1) (meridian f 1) = meridian (a.comp f) 1 :=
    (onLoops_comp f a _ _).symm
  rw [comp,comp]
  apply (winding _).injective
  have same := (Tube.angularHomotopy x).trans H.symm
  have eqn := homotopic_value (winding (a y)).toMonoidHom (b.map a.continuous) (Path.refl (a y)) ⟨same⟩
  have refl (z : Loops Circle (a y)) : rebase (Path.refl _) z=z := by
    apply toPathClass_injective
    simp [rebase,atStart]
  exact eqn.trans (congrArg (winding _) (refl _))

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
private abbrev diskCircle := (Complement.toRound g p L).comp (affine i d hd)

/-- The equality in the round exterior is independent of basing, because
its fundamental group is cyclic. Both parametrizations turn positively in
the ordered affine coordinates (height, minus defining function). -/
theorem round_at (b : Path (diskCircle i hd p L 1) ((Tube.framed g p L).boundary (x,1))) :
    rebase b (Boundary.meridian (Tube.framed g p L).boundary x) = meridian (diskCircle i hd p L) 1 := by
  let f := Complement.toRound g p L
  let c := PathConnectedSpace.somePath (affine i d hd 1) (Tube.affineFiber x 1)
  let E := (Complement.inclusionEquiv g p L _).symm.trans ((affineEquiv i d hd 1).symm.trans (winding 1))
  apply E.injective
  have eqn := homotopic_value (f:=(Tube.framed g p L).boundary.comp (Boundary.fiber x))
    (g:=(Tube.framed g p L).boundary.comp (Boundary.fiber x)) E.toMonoidHom b (c.map f.continuous)
    (Homotopic.refl ((Tube.framed g p L).boundary.comp (Boundary.fiber x)))
  refine eqn.trans (congrArg E ?_)
  have comp (m : C(Circle,Complement.Affine g)) : onLoops f (m 1) (meridian m 1) = meridian (f.comp m) 1 :=
    (onLoops_comp m f _ _).symm
  change rebase (c.map f.continuous) (meridian (f.comp (Tube.affineFiber x)) 1)=_
  rw [←comp,←rebase_naturality,affine_at,comp]

/-- At any common basepoint, a circle freely homotopic to the round fiber
and the marked disk circle yield exactly the same element. -/
theorem round_paths {q : OpenComplement (roundMap p L g)}
    (m n : C(Circle,OpenComplement (roundMap p L g)))
    (eqn : m=(Complement.toRound g p L).comp (affine i d hd))
    (compare : n.Homotopic ((Tube.framed g p L).boundary.comp (Boundary.fiber x)))
    (a : Path q (m 1)) (b : Path q (n 1)) :
    rebase b (meridian n 1)=rebase a (meridian m 1) := by
  subst m
  let e := (rebase a).symm.trans ((Complement.inclusionEquiv g p L _).symm.trans
    ((affineEquiv i d hd 1).symm.trans (winding 1)))
  let b' := b.trans (compare.some.evalAt 1)
  have old := round_at i hd x p L (a.symm.trans b')
  have move (z : Loops _ _) : rebase a (rebase (a.symm.trans b') z) = rebase b' z := by
    apply toPathClass_injective
    simp [rebase,atStart,Path.Homotopic.Quotient.trans_assoc]
  apply e.injective
  exact (homotopic_value e.toMonoidHom b b' compare).trans
    (congrArg e ((move _).symm.trans (congrArg (rebase a) old)))

end EmbeddedSurfaces.Geometry.Rim.VerticalMeridian
#print axioms EmbeddedSurfaces.Geometry.Rim.VerticalMeridian.round_at

#print axioms EmbeddedSurfaces.Geometry.Rim.VerticalMeridian.round_paths
