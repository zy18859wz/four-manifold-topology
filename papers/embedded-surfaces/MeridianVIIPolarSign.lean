import MeridianVIIReflection

/-! The transported polar class rules out the negative pure fiber power for
an orientation-preserving pair on an actual surface in the four-sphere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Set Function Topology ContinuousMap CategoryTheory CategoryTheory.Limits AlgebraicTopology TauCeti
namespace EmbeddedSurfaces.Geometry.MeridianBoundary
open Sign
local notation "R" => ModuleCat.of ℤ ℤ
theorem boundary_right {X : Type} [TopologicalSpace X] {U V : Set X} (u : IsOpen U) (v : IsOpen V)
    (cover : U∪V=univ) (n m : ℕ) (nm : m+1=n) (x : Homology n X) :
    push m (ContinuousMap.inclusion (inter_subset_right (s:=U) (t:=V)))
      (TopCat.mayerVietorisδ (X:=TopCat.of X) R u v cover n m nm x)=0 := by
  let l := ContinuousMap.inclusion (inter_subset_left (s:=U) (t:=V))
  let r := ContinuousMap.inclusion (inter_subset_right (s:=U) (t:=V))
  let M := SSet.mayerVietorisToBiprod R (TopCat.toSSet.map (TopCat.ofHom l)) (TopCat.toSSet.map (TopCat.ofHom r)) m
  let snd := biprod.snd (X:=(integralHomology m).obj (TopCat.of U)) (Y:=(integralHomology m).obj (TopCat.of V))
  let d := TopCat.mayerVietorisδ (X:=TopCat.of X) R u v cover n m nm
  have zero := ConcreteCategory.congr_hom (TopCat.mayerVietorisδ_toBiprod (X:=TopCat.of X) R u v cover n m nm) x
  change M (d x)=0 at zero
  have e := ConcreteCategory.congr_hom (SSet.mayerVietorisToBiprod_snd R (TopCat.toSSet.map (TopCat.ofHom l))
    (TopCat.toSSet.map (TopCat.ofHom r)) m) (d x)
  change snd (M (d x))= -push m r (d x) at e
  exact neg_eq_zero.mp (e.symm.trans ((congrArg snd zero).trans snd.hom.map_zero))

theorem polar_projects_zero {X : ClosedOriented 4} (F : SurfaceIn X) (T : ProductTube F.parametrization) :
    push 3 (ContinuousMap.fst : C(F.surface.carrier × Circle,F.surface.carrier)) (polarClass F T 1 one_pos)=0 := by
  let U := outside F
  let V := Polar.tube T 1
  have target (x : V) : x.val∈T.chart.target := by
    obtain ⟨v,_,h⟩:=x.property; exact h ▸ T.chart.map_source (T.full ▸ mem_univ v)
  let proj : C(V,F.surface.carrier) := ⟨fun x => (T.chart.symm x.val).1,
    (T.chart.symm.continuousOn.comp_continuous continuous_subtype_val target).fst⟩
  let i := ContinuousMap.inclusion (inter_subset_right (s:=U) (t:=V))
  let c := boundaryClass F V (Polar.tube_open T 1) (Polar.tube_inc T one_pos)
  have vanish : push 3 i c=0 := boundary_right (open_outside F) (Polar.tube_open T 1) _ 4 3 rfl _
  change push 3 ContinuousMap.fst (push 3 (Polar.project T 1) c)=0
  rw [←Sign.comp,show ContinuousMap.fst.comp (Polar.project T 1)=proj.comp i from rfl,Sign.comp,vanish]
  exact (push 3 proj).hom.map_zero

theorem acts_surface {S : ClosedOriented 2} (b : S.carrier ≃ₜ S.carrier) (pos : Preserves (X:=S) (Y:=S) b)
    (x : Homology 2 S.carrier) : push 2 (b : C(S.carrier,S.carrier)) x=x := by
  obtain ⟨k,rfl⟩:=S.orientation.surjective x
  let B := push 2 (b : C(S.carrier,S.carrier))
  have eqn : B.hom.comp S.orientation.toLinearMap = S.orientation.toLinearMap := by
    apply LinearMap.ext_ring
    exact pos
  exact DFunLike.congr_fun eqn k

variable (o : Orientation 4 (StandardSphere 4)) (F : SurfaceIn (roundSphere 4 (by decide) o))
  (T : ProductTube F.parametrization)
theorem polar_ne_neg : polarClass F T 1 one_pos≠ -(polarClass F T 1 one_pos) := by
  let d := TopCat.mayerVietorisδ (X:=TopCat.of (StandardSphere 4)) R (open_outside F) T.interior_open
    (show outside F ∪ T.interior=univ by
      apply eq_univ_of_forall; intro x
      exact (em (x∈range F.parametrization)).elim (fun h => Or.inr (contains_surface F T h)) Or.inl) 4 3
  have inj := sphere_delta_injective o F T.interior T.interior_open (contains_surface F T) (tube_proper F T)
  let e := (Seed.WallHomology.homotopyIso (Polar.equivalence T (r:=1) (a:=1/2) (by norm_num) (by norm_num)) 3).toLinearEquiv
  intro bad
  change e (d (o 1))= -e (d (o 1)) at bad
  have en : d (o 1) = -(d (o 1)) := e.injective (bad.trans (e.map_neg _).symm)
  have zn : o (1:ℤ)= -(o 1) := inj (en.trans (d.hom.map_neg _).symm)
  exact (by norm_num : (1:ℤ)≠ -1) (o.injective (zn.trans (o.map_neg _).symm))

variable (A : StandardSphere 4 ≃ₜ StandardSphere 4) (b : F.surface.carrier ≃ₜ F.surface.carrier)
    (square : ∀ x,A (F.parametrization x)=F.parametrization (b x))
    {r a : ℝ} (maps : MapsTo A (Polar.tube T r) (Polar.tube T 1)) (ha : 0<a) (lt : a<r)
theorem excludes_inversion (posA : Preserves (X:=roundSphere 4 (by decide) o) (Y:=roundSphere 4 (by decide) o) A)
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
  exact polar_ne_neg o F T (positive.symm.trans (eqn.trans (reflection _ (acts_surface b posB) x (polar_projects_zero F T))))

end EmbeddedSurfaces.Geometry.MeridianBoundary
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.polar_projects_zero
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.polar_ne_neg
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.excludes_inversion
