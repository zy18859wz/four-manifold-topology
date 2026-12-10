import MeridianVIIDegree

/-! An ambient and surface orientation-preserving homeomorphism preserves
the signed normal meridian of a normalized embedded surface in the four-sphere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.MeridianBoundary
open RimIncidence ProductTube
variable (o : Orientation 4 (StandardSphere 4)) (F : SurfaceIn (roundSphere 4 (Nat.zero_lt_succ 3) o))
  (T : ProductTube F.parametrization)
  (h : positive (roundSphere 4 (Nat.zero_lt_succ 3) o) × positive F.surface) (hc : h∈compatible F)
  (p : F.surface.carrier) (δ : Arrow p (h.2.val p))
  (e : Group.Abelianization (Loops (OpenComplement F.parametrization) (T.boundary (p,1))) ≃* Zc)
  (pos : e (Group.Abelianization.of (Boundary.meridian T.boundary p))=.ofAdd 1)
  (norm : (Boundary.sectionHom T.boundary p).range ≤ commutator _)
include pos norm δ hc in
theorem normalized_sphere_pair :
    ∃ a : Arrow (T.boundary (p,1)) (exteriorAction h hc (T.boundary (p,1))),
      let Φ := Based.equivalence (exteriorAction h hc) a
      Φ (Boundary.meridian T.boundary p)=Boundary.meridian T.boundary p ∧
      Φ.toMonoidHom.comp (Boundary.sectionHom T.boundary p)=
        (Boundary.sectionHom T.boundary p).comp (Based.equivalence h.2.val δ).toMonoidHom := by
  letI := ChartedSpace.locallyPathConnectedSpace (Euclid 2) F.surface.carrier
  letI : PathConnectedSpace F.surface.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  let A := h.1.val
  let b := h.2.val
  obtain ⟨r,hr,maps⟩:=small_frame F F T T A b hc
  let s := r/2
  have hs : 0<s := half_pos hr
  have lt : s<r := half_lt_self hr
  let v := angularGerm F F T T A b hc maps hs lt
  let E := exteriorAction h hc
  let χ := e.toMonoidHom.comp Group.Abelianization.of
  let H := exteriorHomotopy F T A b hc maps hs lt
  obtain ⟨n,⟨K⟩⟩ := Normalized.pure_power T.boundary p χ pos norm v b δ E H
  let base : C(F.surface.carrier × Circle,F.surface.carrier) := (b : C(F.surface.carrier,F.surface.carrier)).comp ContinuousMap.fst
  let Hp := H.trans ((ContinuousMap.Homotopy.refl T.boundary).comp ((ContinuousMap.Homotopy.refl base).prodMk K))
  rcases Normalized.pure_unit T.boundary p e pos norm b δ E n Hp with yes | no
  · subst n
    let Kf := K.compContinuousMap (Boundary.fiber p)
    have e1 : (Normalized.pure F.surface.carrier 1).comp (Boundary.fiber p)=ContinuousMap.id Circle := by
      ext z : 1; exact zpow_one z
    rw [e1] at Kf
    exact Boundary.normalized_bundle T.boundary p v Kf b δ E H χ pos norm
  · subst n
    have e1 : Normalized.pure F.surface.carrier (-1)= (⟨fun w => w.2⁻¹,by fun_prop⟩ : C(F.surface.carrier × Circle,Circle)) := by
      ext w : 1; exact zpow_neg_one w.2
    rw [e1] at K
    exact False.elim (excludes_inversion o F T A b hc maps hs lt h.1.property h.2.property ⟨K⟩)

end EmbeddedSurfaces.Geometry.MeridianBoundary
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.normalized_sphere_pair
