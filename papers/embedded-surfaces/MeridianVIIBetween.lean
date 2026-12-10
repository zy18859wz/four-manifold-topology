import MeridianVIISpherePair

/-! Between distinct framed embedded surfaces, a homeomorphism of pairs sends
a physical normal circle to a power of the target normal circle. Opposite
framings are allowed. Cyclic meridian-generated abelianizations give a unit power. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.MeridianBoundary
open RimIncidence
variable {X Y : ClosedOriented 4} (F : SurfaceIn X) (G : SurfaceIn Y)
  (T : ProductTube F.parametrization) (T' : ProductTube G.parametrization)
  (A : X.carrier ≃ₜ Y.carrier) (b : F.surface.carrier ≃ₜ G.surface.carrier)
  (square : ∀ x,A (F.parametrization x)=G.parametrization (b x))

def exteriorBetween {r a : ℝ} (maps : MapsTo A (Polar.tube T r) (Polar.tube T' 1)) (ha : 0<a) (lt : a<r) :
    (((complementHomeomorph A b square) : C(OpenComplement F.parametrization,OpenComplement G.parametrization)).comp T.boundary).Homotopy
      (T'.boundary.comp (overBase F G b (angularGerm F G T T' A b square maps ha lt))) := by
  let E := (complementHomeomorph A b square : C(OpenComplement F.parametrization,OpenComplement G.parametrization))
  let f := (onOverlap F G _ _ A b square maps).comp (Polar.slice T a ha lt)
  let H := (ContinuousMap.Homotopy.refl E).comp (Polar.expand T ha).symm
  let K := (Polar.radialProjection T' (r:=1) (a:=1/2) (by norm_num) (by norm_num)).compContinuousMap f
  let L := (ContinuousMap.Homotopy.refl T'.boundary).comp (overBaseHomotopy F G T T' A b square maps ha lt)
  exact (H.trans K).trans L

private theorem fiberPower {S : Type} [TopologicalSpace S] [LocallyCompactSpace S] [ConnectedSpace S]
    (v : C(S × Circle,Circle)) (p : S) : ∃ n : ℤ,
    (v.comp (Boundary.fiber p)).Homotopic (Normalized.powerCircle n) := by
  obtain ⟨n,⟨K⟩⟩:=Angular.to_power v
  let path := PathConnectedSpace.somePath (v (p,1)) (1:Circle)
  refine ⟨n,⟨(K.compContinuousMap (Boundary.fiber p)).trans {
    toFun := fun w => path w.1 * w.2^n
    continuous_toFun := by fun_prop
    map_zero_left := by intro w; simp [path,Angular.powerMap,Boundary.fiber]
    map_one_left := by intro w; simp [Normalized.powerCircle] }⟩⟩

private theorem follow {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) {x : X} {y : Y} (a : Arrow y (f x)) (k : Loops X x) :
    onLoops g y (mapBasedLoops f a k)=mapBasedLoops (g.comp f) (a.map g) k := by
  rw [←Based.based_refl,Based.compose]; simp
private theorem precede {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) {x : X} {z : Z} (a : Arrow z (g (f x))) (k : Loops X x) :
    mapBasedLoops g a (onLoops f x k)=mapBasedLoops (g.comp f) a k := by
  rw [←Based.based_refl,Based.compose]; simp

private theorem from_circle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(Circle,X)) (j : C(Circle,Y)) (E : X ≃ₜ Y) (n : ℤ)
    (H : ((E : C(X,Y)).comp g).Homotopy (j.comp (Normalized.powerCircle n))) :
    ∃ a : Arrow (j 1) (E (g 1)), Based.equivalence E a (meridian g 1)=(meridian j 1)^n := by
  let w := (winding (1:Circle)).symm (.ofAdd 1)
  let ζ := Normalized.powerWhisker n
  let a := ζ.map j ▷ (Path.Homotopic.Quotient.mk (H.evalAt 1)).symm
  have deg : mapBasedLoops (Normalized.powerCircle n) ζ w=w^n := by
    apply (winding (1:Circle)).injective
    rw [map_zpow,show winding 1 w=.ofAdd 1 from MulEquiv.apply_symm_apply ..,Normalized.degree n]
    exact congrArg Multiplicative.ofAdd (mul_one n).symm
  refine ⟨a,?_⟩
  change mapBasedLoops (E : C(X,Y)) a (onLoops g 1 w)=(onLoops j 1 w)^n
  rw [precede]
  apply Eq.trans (Based.homotopy H 1 (ζ.map j) w)
  exact (follow (Normalized.powerCircle n) j ζ w).symm.trans
    ((congrArg (onLoops j 1) deg).trans (map_zpow ..))

theorem physical_power (p : F.surface.carrier) (q : G.surface.carrier) :
    ∃ (a : Arrow (T'.boundary (q,1)) (complementHomeomorph A b square (T.boundary (p,1)))) (n : ℤ),
      Based.equivalence (complementHomeomorph A b square) a (Boundary.meridian T.boundary p) =
        (Boundary.meridian T'.boundary q)^n := by
  let _ := ChartedSpace.locallyPathConnectedSpace (Euclid 2) G.surface.carrier
  let _ : PathConnectedSpace G.surface.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨r,hr,maps⟩:=small_frame F G T T' A b square
  let v := angularGerm F G T T' A b square maps (half_pos hr) (half_lt_self hr)
  let H := exteriorBetween F G T T' A b square maps (half_pos hr) (half_lt_self hr)
  obtain ⟨n,⟨K⟩⟩:=fiberPower v p
  let β := PathConnectedSpace.somePath (b p) q
  let L : ((overBase F G b v).comp (Boundary.fiber p)).Homotopy
      ((Boundary.fiber q).comp (Normalized.powerCircle n)) := {
    toFun := fun w => (β w.1,K w)
    continuous_toFun := (β.continuous.comp continuous_fst).prodMk K.continuous
    map_zero_left := by intro z; rw [K.apply_zero]; simp [β,overBase,Boundary.fiber]
    map_one_left := by intro z; rw [K.apply_one]; simp [β,Boundary.fiber] }
  let g := T.boundary.comp (Boundary.fiber p)
  let j := T'.boundary.comp (Boundary.fiber q)
  let E := complementHomeomorph A b square
  obtain ⟨a,eqn⟩:=from_circle g j E n ((H.compContinuousMap (Boundary.fiber p)).trans
      ((ContinuousMap.Homotopy.refl T'.boundary).comp L))
  exact ⟨a,n,eqn⟩

theorem between (p : F.surface.carrier) (q : G.surface.carrier)
    (e : Group.Abelianization (Loops (OpenComplement F.parametrization) (T.boundary (p,1))) ≃* Zc)
    (e' : Group.Abelianization (Loops (OpenComplement G.parametrization) (T'.boundary (q,1))) ≃* Zc)
    (pos : e (Group.Abelianization.of (Boundary.meridian T.boundary p))=.ofAdd 1)
    (pos' : e' (Group.Abelianization.of (Boundary.meridian T'.boundary q))=.ofAdd 1) :
    ∃ a : Arrow (T'.boundary (q,1)) (complementHomeomorph A b square (T.boundary (p,1))),
      let Φ := Based.equivalence (complementHomeomorph A b square) a
      Φ (Boundary.meridian T.boundary p)=Boundary.meridian T'.boundary q ∨
        Φ (Boundary.meridian T.boundary p)=(Boundary.meridian T'.boundary q)⁻¹ := by
  obtain ⟨a,n,im⟩:=physical_power F G T T' A b square p q
  let Φ := Based.equivalence (complementHomeomorph A b square) a
  let W := e.symm.trans (Φ.abelianizationCongr.trans e')
  have val : W (.ofAdd 1)=.ofAdd n := by
    rw [←pos]
    change e' (Φ.abelianizationCongr (e.symm (e (Group.Abelianization.of _))))=_
    rw [e.symm_apply_apply]
    change e' (Group.Abelianization.of (Based.equivalence (complementHomeomorph A b square) a _))=_
    rw [im,map_zpow,map_zpow,pos']
    exact congrArg Multiplicative.ofAdd (mul_one n)
  obtain ⟨y,hy⟩:=W.surjective (.ofAdd 1)
  have eqn : W y=W (.ofAdd 1)^y.toAdd := MonoidHom.apply_mint Zc W.toMonoidHom y
  rw [val,hy] at eqn
  have h : n*y.toAdd=1 := by simpa [mul_comm] using congrArg Multiplicative.toAdd eqn.symm
  refine ⟨a,?_⟩
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with rfl|rfl
  · exact Or.inl (by simpa using im)
  · exact Or.inr (by simpa using im)
end EmbeddedSurfaces.Geometry.MeridianBoundary
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.physical_power
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.between
