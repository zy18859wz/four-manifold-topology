import MeridianVIIPolar

/-! The boundary fundamental class for a compact embedded surface transforms by
the angular map of an arbitrary positive ambient pair homeomorphism. The base
coordinate of that map is homotoped to the actual surface homeomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Topology ContinuousMap CategoryTheory
namespace EmbeddedSurfaces.Geometry.MeridianBoundary
variable {X Y : ClosedOriented 4} (F : SurfaceIn X) (G : SurfaceIn Y)
variable (T : ProductTube F.parametrization) (T' : ProductTube G.parametrization)
variable (A : X.carrier ≃ₜ Y.carrier) (b : F.surface.carrier ≃ₜ G.surface.carrier)
    (square : ∀ x, A (F.parametrization x)=G.parametrization (b x))
include square in
theorem small_frame : ∃ r : ℝ, 0<r ∧ MapsTo A (Polar.tube T r) (Polar.tube T' 1) := by
  let U := (A ∘ T.chart) ⁻¹' Polar.tube T' 1
  have op : IsOpen U := (Polar.tube_open T' 1).preimage (A.continuous.comp T.continuous_chart)
  have core : univ ×ˢ ({0} : Set ℂ) ⊆ U := by
    rintro ⟨x,z⟩ ⟨_,hz⟩
    obtain rfl : z=0 := hz
    change A (T.chart (x,0))∈Polar.tube T' 1
    rw [T.zero,square]
    exact Polar.tube_inc T' one_pos (mem_range_self _)
  obtain ⟨W,V,_,ov,all,zero,sub⟩ := generalized_tube_lemma (isCompact_univ (X:=F.surface.carrier))
    (isCompact_singleton (x:=(0:ℂ))) op core
  obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp ov 0 (zero (mem_singleton _))
  refine ⟨r,hr,?_⟩
  rintro _ ⟨⟨x,z⟩,hz,rfl⟩
  exact sub ⟨all (mem_univ x),ball (by simpa [Metric.mem_ball] using hz)⟩

variable {r : ℝ} (maps : MapsTo A (Polar.tube T r) (Polar.tube T' 1))
variable {a : ℝ} (ha : 0<a) (lt : a<r)

def coordinateGerm : C(F.surface.carrier × Circle,G.surface.carrier × Circle) :=
  (Polar.project T' 1).comp ((onOverlap F G _ _ A b square maps).comp (Polar.slice T a ha lt))

def angularGerm : C(F.surface.carrier × Circle,Circle) :=
  ContinuousMap.snd.comp (coordinateGerm F G T T' A b square maps ha lt)

def overBase (ang : C(F.surface.carrier × Circle,Circle)) : C(F.surface.carrier × Circle,G.surface.carrier × Circle) :=
  ((b : C(F.surface.carrier,G.surface.carrier)).comp ContinuousMap.fst).prodMk ang

/-- Radially collapse only the first chart coordinate to the surface, retaining
the measured target angle on the entire normal circle at the fixed positive radius. -/
def overBaseHomotopy : (coordinateGerm F G T T' A b square maps ha lt).Homotopy
    (overBase F G b (angularGerm F G T T' A b square maps ha lt)) := by
  let rad (t : unitInterval) := (1-t.val)*a
  have nonneg (t : unitInterval) : 0≤rad t := mul_nonneg (sub_nonneg.mpr t.property.2) ha.le
  have bound (t : unitInterval) : rad t < r :=
    lt_of_le_of_lt (mul_le_of_le_one_left ha.le (by linarith [t.property.1])) lt
  let path : C(unitInterval × (F.surface.carrier × Circle),X.carrier) :=
    ⟨fun w => T.chart (w.2.1,rad w.1 • (w.2.2:ℂ)),by apply T.continuous_chart.comp; dsimp [rad]; fun_prop⟩
  have into (w) : A (path w) ∈ T'.chart.target := by
    have h : path w∈Polar.tube T r := ⟨_,by
      change ‖rad w.1 • (w.2.2:ℂ)‖<r
      simpa [norm_smul,abs_of_nonneg (nonneg _)] using bound w.1,rfl⟩
    obtain ⟨v,_,eqn⟩:=maps h
    exact eqn ▸ T'.chart.map_source (T'.full ▸ mem_univ v)
  let pr : C(unitInterval × (F.surface.carrier × Circle),G.surface.carrier × ℂ) :=
    ⟨fun w => T'.chart.symm (A (path w)),T'.chart.symm.continuousOn.comp_continuous
      (A.continuous.comp path.continuous) into⟩
  refine {
    toFun := fun w => ((pr w).1,angularGerm F G T T' A b square maps ha lt w.2)
    continuous_toFun := pr.continuous.fst.prodMk ((angularGerm ..).continuous.comp continuous_snd)
    map_zero_left := ?_
    map_one_left := ?_ }
  · intro w
    apply Prod.ext
    swap; · rfl
    change (T'.chart.symm (A (T.chart (w.1,rad 0 • (w.2:ℂ))))).1=(T'.chart.symm (A (T.chart (w.1,a • (w.2:ℂ))))).1
    simp [rad]
  · intro w
    apply Prod.ext
    swap; · rfl
    change (T'.chart.symm (A (T.chart (w.1,rad 1 • (w.2:ℂ))))).1=b w.1
    have rt : rad 1=0 := by simp [rad]
    rw [rt,zero_smul,T.zero,square,←T'.zero,T'.chart.left_inv (T'.full ▸ mem_univ _)]

theorem preserves_polar (pos : Preserves (X:=X) (Y:=Y) A) :
    (integralHomology 3).map (TopCat.ofHom (overBase F G b (angularGerm F G T T' A b square maps ha lt)))
      (polarClass F T 1 one_pos)=polarClass G T' 1 one_pos := by
  have hr := ha.trans lt
  rw [polarClass_eq F T one_pos hr]
  let i := onOverlap F G (Polar.tube T r) (Polar.tube T' 1) A b square maps
  let e := Seed.WallHomology.homotopyIso (Polar.equivalence T ha lt) 3
  have back : (integralHomology 3).map (TopCat.ofHom (Polar.slice T a ha lt)) (polarClass F T r hr) =
      boundaryClass F _ (Polar.tube_open T r) (Polar.tube_inc T hr) :=
    e.toLinearEquiv.symm_apply_apply _
  have forward := naturality F G (Polar.tube T r) (Polar.tube_open T r) (Polar.tube_inc T hr) (Polar.tube T' 1)
      (Polar.tube_open T' 1) (Polar.tube_inc T' one_pos) A b square pos maps
  have H : (integralHomology 3).map (TopCat.ofHom (coordinateGerm F G T T' A b square maps ha lt)) =
      (integralHomology 3).map (TopCat.ofHom (overBase F G b (angularGerm F G T T' A b square maps ha lt))) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (overBaseHomotopy F G T T' A b square maps ha lt) (ModuleCat.of ℤ ℤ) 3
  rw [←H]
  change (integralHomology 3).map (TopCat.ofHom (Polar.slice T a ha lt) ≫ TopCat.ofHom i ≫ TopCat.ofHom (Polar.project T' 1)) _=_
  rw [Functor.map_comp,Functor.map_comp]
  change (integralHomology 3).map (TopCat.ofHom (Polar.project T' 1))
    ((integralHomology 3).map (TopCat.ofHom i) ((integralHomology 3).map (TopCat.ofHom (Polar.slice T a ha lt)) _))=_
  rw [back,forward]
  rfl

/-- A physical pair homeomorphism supplies its own small comparison radius. -/
theorem exists_positive_germ (pos : Preserves (X:=X) (Y:=Y) A) :
    ∃ (r : ℝ) (hr : 0<r) (maps : MapsTo A (Polar.tube T r) (Polar.tube T' 1)),
      (integralHomology 3).map (TopCat.ofHom
        (overBase F G b (angularGerm F G T T' A b square maps (half_pos hr) (half_lt_self hr))))
        (polarClass F T 1 one_pos)=polarClass G T' 1 one_pos := by
  obtain ⟨r,hr,maps⟩ := small_frame F G T T' A b square
  exact ⟨r,hr,maps,preserves_polar F G T T' A b square maps (half_pos hr) (half_lt_self hr) pos⟩
end EmbeddedSurfaces.Geometry.MeridianBoundary
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.overBaseHomotopy
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.preserves_polar
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.exists_positive_germ
