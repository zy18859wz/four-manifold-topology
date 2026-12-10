import MeridianVIISpherePair

/-! A change of exterior basing acts by inner conjugation. Hence the entire
exterior abelianization and the signed character are fixed for every basing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.MeridianBoundary
open RimIncidence ProductTube
private theorem whiskers {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y)
    {x : X} {y : Y} (a d : Arrow y (f x)) (g : Loops X x) :
    Group.Abelianization.of (Based.equivalence f a g)=Group.Abelianization.of (Based.equivalence f d g) := by
  let t := toLoop (a ▷ d.symm)
  have h : Based.equivalence f a g = t * Based.equivalence f d g * t⁻¹ := by
    apply toPathClass_injective
    simp [t,Based.equivalence_apply,rev_trans,Path.Homotopic.Quotient.trans_assoc]
  rw [h,map_mul,map_mul,map_inv]
  simp [mul_assoc,mul_left_comm,mul_comm]

variable (o : Orientation 4 (StandardSphere 4)) (F : SurfaceIn (roundSphere 4 (Nat.zero_lt_succ 3) o))
  (T : ProductTube F.parametrization)
  (h : positive (roundSphere 4 (Nat.zero_lt_succ 3) o) × positive F.surface) (hc : h∈compatible F)
  (p : F.surface.carrier)
  (e : Group.Abelianization (Loops (OpenComplement F.parametrization) (T.boundary (p,1))) ≃* Zc)
  (pos : e (Group.Abelianization.of (Boundary.meridian T.boundary p))=.ofAdd 1)
  (norm : (Boundary.sectionHom T.boundary p).range ≤ commutator _)
include pos norm in
theorem abelianization_fixed (a : Arrow (T.boundary (p,1)) (exteriorAction h hc (T.boundary (p,1)))) :
    (Based.equivalence (exteriorAction h hc) a).abelianizationCongr=MulEquiv.refl _ := by
  let _ := ChartedSpace.locallyPathConnectedSpace (Euclid 2) F.surface.carrier
  let _ : PathConnectedSpace F.surface.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  let δ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath p (h.2.val p))
  obtain ⟨a₀,mark,_⟩:=normalized_sphere_pair o F T h hc p δ e pos norm
  let φ := Based.equivalence (exteriorAction h hc) a
  let W := e.symm.trans (φ.abelianizationCongr.trans e)
  let M := Boundary.meridian T.boundary p
  have fixed : W (.ofAdd 1)=.ofAdd 1 := by
    rw [←pos]
    change e (φ.abelianizationCongr (e.symm (e (Group.Abelianization.of M))))=_
    rw [e.symm_apply_apply]
    change e (Group.Abelianization.of (Based.equivalence (exteriorAction h hc) a M))=_
    exact congrArg e ((whiskers _ a a₀ M).trans (congrArg Group.Abelianization.of mark))
  ext x
  have eqn := MonoidHom.apply_mint Zc W.toMonoidHom (e x)
  change W (e x)=W (.ofAdd 1)^(e x).toAdd at eqn
  rw [fixed] at eqn
  have hval : W (e x)=e x := eqn.trans (MonoidHom.apply_mint Zc (MonoidHom.id Zc) (e x)).symm
  change e (φ.abelianizationCongr (e.symm (e x)))=e x at hval
  rw [e.symm_apply_apply] at hval
  exact e.injective hval

include pos norm in
theorem character_fixed (a : Arrow (T.boundary (p,1)) (exteriorAction h hc (T.boundary (p,1))))
    (g : Loops (OpenComplement F.parametrization) (T.boundary (p,1))) :
    e (Group.Abelianization.of (Based.equivalence (exteriorAction h hc) a g))=e (Group.Abelianization.of g) :=
  congrArg e (DFunLike.congr_fun (abelianization_fixed o F T h hc p e pos norm a) (Group.Abelianization.of g))
end EmbeddedSurfaces.Geometry.MeridianBoundary
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.abelianization_fixed
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.character_fixed
