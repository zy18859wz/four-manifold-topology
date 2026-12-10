import MeridianVIIReflection

/-! Compare the measured angular map with the actual map of open exteriors, at
the unit-radius boundary used for the based push-off. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.MeridianBoundary
namespace Polar
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : S→X} (T : ProductTube f)

def includeW (r : ℝ) : C(W T r, OpenComplement f) := ContinuousMap.inclusion inter_subset_left
private theorem positiveOff {w : S × Circle} {s : ℝ} (hs : 0<s) : T.chart (w.1,s • (w.2:ℂ))∉range f := by
  rintro ⟨v,h⟩
  have eqn := T.chart.injOn (T.full ▸ mem_univ (v,0)) (T.full ▸ mem_univ _) ((T.zero v).trans h)
  exact (smul_ne_zero hs.ne' w.2.coe_ne_zero) (congrArg Prod.snd eqn).symm

def atRadius (s : ℝ) (hs : 0<s) : C(S × Circle,OpenComplement f) :=
  ⟨fun w => ⟨T.chart (w.1,s • (w.2:ℂ)),positiveOff T hs⟩,by apply Continuous.subtype_mk; apply T.continuous_chart.comp; fun_prop⟩

def expand {s : ℝ} (hs : 0<s) : (atRadius T s hs).Homotopy T.boundary where
  toFun w := ⟨T.chart (w.2.1,((1-w.1.val)*s+w.1.val*1) • (w.2.2:ℂ)), positiveOff T
    (show (1-w.1.val)*s+w.1.val*1 ∈ Ioi 0 from convex_Ioi 0 hs one_pos (sub_nonneg.mpr w.1.2.2) w.1.2.1 (sub_add_cancel ..))⟩
  continuous_toFun := by apply Continuous.subtype_mk; apply T.continuous_chart.comp; fun_prop
  map_zero_left w := by apply Subtype.ext; simp [atRadius]
  map_one_left w := by apply Subtype.ext; simp [ProductTube.boundary]

def radialProjection {r a : ℝ} (ha : 0<a) (lt : a<r) :
    (includeW T r).Homotopy (T.boundary.comp (project T r)) := by
  let H := (equivalence T ha lt).left_inv.some.symm
  let K := (ContinuousMap.Homotopy.refl (includeW T r)).comp H
  exact K.trans ((expand T ha).compContinuousMap (project T r))
end Polar

variable {X : ClosedOriented 4} (F : SurfaceIn X) (T : ProductTube F.parametrization)
  (A : X.carrier ≃ₜ X.carrier) (b : F.surface.carrier ≃ₜ F.surface.carrier)
  (square : ∀ s, A (F.parametrization s)=F.parametrization (b s)) {r a : ℝ}
  (maps : MapsTo A (Polar.tube T r) (Polar.tube T 1)) (ha : 0<a) (lt : a<r)

def exteriorHomotopy :
    (((complementHomeomorph A b square) : C(OpenComplement F.parametrization,OpenComplement F.parametrization)).comp T.boundary).Homotopy
      (T.boundary.comp (Boundary.bundleMap b (angularGerm F F T T A b square maps ha lt))) := by
  let E := (complementHomeomorph A b square : C(OpenComplement F.parametrization,OpenComplement F.parametrization))
  let f := (onOverlap F F (Polar.tube T r) (Polar.tube T 1) A b square maps).comp (Polar.slice T a ha lt)
  let H := (ContinuousMap.Homotopy.refl E).comp (Polar.expand T ha).symm
  let K := (Polar.radialProjection T (r:=1) (a:=1/2) (by norm_num) (by norm_num)).compContinuousMap f
  let L := (ContinuousMap.Homotopy.refl T.boundary).comp (overBaseHomotopy F F T T A b square maps ha lt)
  exact (H.trans K).trans L
end EmbeddedSurfaces.Geometry.MeridianBoundary
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.exteriorHomotopy
