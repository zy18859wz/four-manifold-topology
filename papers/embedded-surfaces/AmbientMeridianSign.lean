import MeridianVIISpherePair
import ProductChartTurn

/-! The signed normal meridian is preserved by positive self-homeomorphisms
of an embedded oriented pair in any closed oriented four-manifold where top
homology injects into local homology at every point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
open Set Function Topology ContinuousMap CategoryTheory CategoryTheory.Limits AlgebraicTopology TauCeti
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.MeridianBoundary
open Sign RimIncidence ProductTube
local notation "R" => ModuleCat.of ℤ ℤ

/-- If localization is injective at a missed point, the inclusion of the
subset kills top homology. This holds equally for nonopen subsets. -/
theorem inclusion_zero_of_localization {Y : Type} [TopologicalSpace Y] {U : Set Y}
    (p : Y) (hp : p∉U) (inj : Injective ((ChartLocalization.puncture p).singularHomologyπ R 4)) :
    (integralHomology 4).map (TopCat.ofHom (ContinuousMap.subtypeVal U))=0 := by
  let V := ({p}ᶜ : Set Y)
  have sub : U ⊆ V := by
    intro x hx he
    exact hp ((mem_singleton_iff.mp he) ▸ hx)
  let i := TopCat.ofHom (ContinuousMap.inclusion sub)
  let j := TopCat.ofHom (ContinuousMap.subtypeVal V)
  let π := (ChartLocalization.puncture p).singularHomologyπ R 4
  let _ : Mono π := (ModuleCat.mono_iff_injective _).mpr inj
  have z : (integralHomology 4).map j ≫ π = 0 :=
    (ChartLocalization.puncture p).homologyMap_comp_singularHomologyπ R 4
  have zj : (integralHomology 4).map j=0 := (cancel_mono π).mp (z.trans (zero_comp.symm))
  change (integralHomology 4).map (i ≫ j)=0
  rw [Functor.map_comp,zj,Limits.comp_zero]

variable {X : ClosedOriented 4}
  (localize : ∀ p : X.carrier, Injective ((ChartLocalization.puncture p).singularHomologyπ R 4))
  (F : SurfaceIn X)

private theorem ambient_cover (N : Set X.carrier) (inc : range F.parametrization ⊆ N) :
    outside F ∪ N=univ := by
  apply eq_univ_of_forall
  intro x
  exact (em (x∈range F.parametrization)).elim (fun h => Or.inr (inc h)) Or.inl

include localize in
theorem ambient_delta_injective (N : Set X.carrier) (hN : IsOpen N) (inc : range F.parametrization ⊆ N)
    (proper : ∃ p,p∉N) :
    Injective (TopCat.mayerVietorisδ (X:=TopCat.of X.carrier) R (open_outside F) hN (ambient_cover F N inc) 4 3) := by
  let p := F.parametrization (Classical.arbitrary F.surface.carrier)
  have hp : p∉outside F := fun h => h (mem_range_self _)
  obtain ⟨q,hq⟩ := proper
  let d := TopCat.mayerVietorisδ (X:=TopCat.of X.carrier) R (open_outside F) hN (ambient_cover F N inc) 4 3
  have mono : Mono d := (TopCat.mayerVietoris_exact₃ (X:=TopCat.of X.carrier) R (open_outside F) hN
    (ambient_cover F N inc) 4 3).mono_g (by
      apply biprod.hom_ext'
      · rw [SSet.inl_mayerVietorisFromBiprod,Limits.comp_zero]
        exact inclusion_zero_of_localization p hp (localize p)
      · rw [SSet.inr_mayerVietorisFromBiprod,Limits.comp_zero]
        exact inclusion_zero_of_localization q hq (localize q))
  exact (ModuleCat.mono_iff_injective d).mp mono

variable (T : ProductTube F.parametrization)
include localize in
theorem ambient_polar_ne_neg : polarClass F T 1 one_pos≠ -(polarClass F T 1 one_pos) := by
  let d := TopCat.mayerVietorisδ (X:=TopCat.of X.carrier) R (open_outside F) T.interior_open
    (show outside F ∪ T.interior=univ by
      apply eq_univ_of_forall; intro x
      exact (em (x∈range F.parametrization)).elim (fun h => Or.inr (contains_surface F T h)) Or.inl) 4 3
  have inj := ambient_delta_injective localize F T.interior T.interior_open (contains_surface F T) (tube_proper F T)
  let e := (Seed.WallHomology.homotopyIso (Polar.equivalence T (r:=1) (a:=1/2) (by norm_num) (by norm_num)) 3).toLinearEquiv
  intro bad
  change e (d (X.orientation 1))= -e (d (X.orientation 1)) at bad
  have en : d (X.orientation 1) = -(d (X.orientation 1)) := e.injective (bad.trans (e.map_neg _).symm)
  have zn : X.orientation (1:ℤ)= -(X.orientation 1) := inj (en.trans (d.hom.map_neg _).symm)
  exact (by norm_num : (1:ℤ)≠ -1) (X.orientation.injective (zn.trans (X.orientation.map_neg _).symm))

variable (A : X.carrier ≃ₜ X.carrier) (b : F.surface.carrier ≃ₜ F.surface.carrier)
    (square : ∀ x,A (F.parametrization x)=F.parametrization (b x))
    {r a : ℝ} (maps : MapsTo A (Polar.tube T r) (Polar.tube T 1)) (ha : 0<a) (lt : a<r)
include localize in
theorem ambient_excludes_inversion (posA : Preserves (X:=X) (Y:=X) A)
    (posB : Preserves (X:=F.surface) (Y:=F.surface) b) :
    ¬(angularGerm F F T T A b square maps ha lt).Homotopic
      (⟨fun p => p.2⁻¹,by fun_prop⟩ : C(F.surface.carrier × Circle,Circle)) := by
  rintro ⟨H⟩
  let B : C(F.surface.carrier × Circle,F.surface.carrier) := (b : C(F.surface.carrier,F.surface.carrier)).comp ContinuousMap.fst
  let K := (ContinuousMap.Homotopy.refl B).prodMk H
  let x := polarClass F T 1 one_pos
  have eqn : push 3 (overBase F F b (angularGerm F F T T A b square maps ha lt)) x=
      push 3 (Arcs.inversion (b : C(F.surface.carrier,F.surface.carrier))) x := htpy 3 K x
  have positive := preserves_polar F F T T A b square maps ha lt posA
  exact ambient_polar_ne_neg localize F T (positive.symm.trans (eqn.trans (reflection _ (acts_surface b posB) x (polar_projects_zero F T))))

variable (h : positive X × positive F.surface) (hc : h∈compatible F)
  (p : F.surface.carrier) (δ : Arrow p (h.2.val p))
  (e : Group.Abelianization (Loops (OpenComplement F.parametrization) (T.boundary (p,1))) ≃* Zc)
  (pos : e (Group.Abelianization.of (Boundary.meridian T.boundary p))=.ofAdd 1)
  (norm : (Boundary.sectionHom T.boundary p).range ≤ commutator _)
include localize pos norm δ hc in
/-- For each prescribed surface basepath there is an exterior basepath whose
induced automorphism fixes the signed meridian exactly and commutes with the
normalized surface push-off. Top-degree localization injectivity suffices. -/
theorem normalized_pair :
    ∃ a : Arrow (T.boundary (p,1)) (exteriorAction h hc (T.boundary (p,1))),
      let Φ := Based.equivalence (exteriorAction h hc) a
      Φ (Boundary.meridian T.boundary p)=Boundary.meridian T.boundary p ∧
      Φ.toMonoidHom.comp (Boundary.sectionHom T.boundary p)=
        (Boundary.sectionHom T.boundary p).comp (Based.equivalence h.2.val δ).toMonoidHom := by
  let _ := ChartedSpace.locallyPathConnectedSpace (Euclid 2) F.surface.carrier
  let _ : PathConnectedSpace F.surface.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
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
    exact False.elim (ambient_excludes_inversion localize F T A b hc maps hs lt h.1.property h.2.property ⟨K⟩)

end EmbeddedSurfaces.Geometry.MeridianBoundary
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.inclusion_zero_of_localization
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.ambient_delta_injective
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.ambient_polar_ne_neg
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.ambient_excludes_inversion
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.normalized_pair
