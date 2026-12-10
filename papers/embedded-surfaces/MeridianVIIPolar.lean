import MeridianVIIBoundaryClass
import SeedWallHomology

/-! Angular projection in a bounded punctured normal frame. The induced integral
boundary class in the product with the circle is independent of the tube radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Function Topology ContinuousMap CategoryTheory
namespace EmbeddedSurfaces.Geometry.MeridianBoundary
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : S → X}
namespace Polar
variable (T : ProductTube f)

def tube (r : ℝ) := T.chart '' {x : S × ℂ | ‖x.2‖ < r}
abbrev W (r : ℝ) := ↥((range f)ᶜ ∩ tube T r)
theorem tube_open (r : ℝ) : IsOpen (tube T r) :=
  (T.chart.isOpenEmbedding T.full).isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
theorem tube_inc {r : ℝ} (hr : 0<r) : range f ⊆ tube T r := by
  rintro _ ⟨x,rfl⟩
  exact ⟨(x,0),by simpa using hr,T.zero x⟩
theorem tube_mono {r s : ℝ} (h : r≤s) : tube T r ⊆ tube T s :=
  image_mono (fun _ hx => lt_of_lt_of_le hx h)

private theorem src (p : S × ℂ) : p∈T.chart.source := T.full ▸ mem_univ p
private theorem coord {r : ℝ} (p : W T r) : T.chart.symm p.val∈{x : S × ℂ | ‖x.2‖<r} ∧ p.val∈T.chart.target := by
  obtain ⟨v,hv,ev⟩:=p.2.2
  rw [←ev,T.chart.left_inv (src T v)]
  exact ⟨hv,T.chart.map_source (src T v)⟩
private abbrev uv {r : ℝ} (p : W T r) := T.chart.symm p.val
private theorem nz {r : ℝ} (p : W T r) : (uv T p).2≠0 := by
  intro h
  apply p.2.1
  refine ⟨(uv T p).1,?_⟩
  rw [←T.zero,←h]
  exact T.chart.right_inv (coord T p).2
private theorem cont_uv {r : ℝ} : Continuous (uv T (r:=r)) :=
  T.chart.symm.continuousOn.comp_continuous continuous_subtype_val (fun p => (coord T p).2)
private def angular {r : ℝ} (p : W T r) : Circle :=
  ⟨‖(uv T p).2‖⁻¹ • (uv T p).2,by apply mem_sphere_zero_iff_norm.mpr; simp [norm_ne_zero_iff.mpr (nz T p)]⟩

def project (r : ℝ) : C(W T r,S × Circle) :=
  ⟨fun p => ((uv T p).1,angular T p),
    (cont_uv T).fst.prodMk ((((cont_uv T).snd.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (nz T p))).smul
      (cont_uv T).snd).subtype_mk _)⟩

private def point {r : ℝ} (p : S × Circle) (a : ℝ) (ha : 0<a) (lt : a<r) : W T r :=
  ⟨T.chart (p.1,a • (p.2:ℂ)),by
    rintro ⟨x,h⟩
    have e := T.chart.injOn (src T (x,0)) (src T _) ((T.zero x).trans h)
    exact (smul_ne_zero ha.ne' p.2.coe_ne_zero) (congrArg Prod.snd e).symm,
    ⟨(p.1,a • (p.2:ℂ)),by simpa [norm_smul,abs_of_pos ha] using lt,rfl⟩⟩

def slice {r : ℝ} (a : ℝ) (ha : 0<a) (lt : a<r) : C(S × Circle,W T r) :=
  ⟨fun p => point T p a ha lt,by
    apply Continuous.subtype_mk
    apply T.continuous_chart.comp
    fun_prop⟩

theorem project_slice {r a : ℝ} (ha : 0<a) (lt : a<r) (p : S × Circle) :
    project T r (slice T a ha lt p)=p := by
  have e : uv T (slice T a ha lt p)=(p.1,a • (p.2:ℂ)) := T.chart.left_inv (src T _)
  apply Prod.ext
  · change (uv T _).1=p.1
    rw [e]
  · apply Subtype.ext
    change ‖(uv T _).2‖⁻¹ • (uv T _).2=_
    rw [e]
    simp [abs_of_pos ha,ha.ne']

private def slide {r a : ℝ} (_ha : 0<a) (_lt : a<r) (w : unitInterval × W T r) : ℝ :=
  (1-w.1.val)*a+w.1.val*‖(uv T w.2).2‖
private theorem slide_mem {r a : ℝ} (ha : 0<a) (lt : a<r) (w : unitInterval × W T r) :
    slide T ha lt w ∈ Ioo 0 r :=
  convex_Ioo 0 r ⟨ha,lt⟩ ⟨norm_pos_iff.mpr (nz T w.2),(coord T w.2).1⟩
    (sub_nonneg.mpr w.1.property.2) w.1.property.1 (sub_add_cancel ..)

private theorem slide_cont {r a : ℝ} (ha : 0<a) (lt : a<r) : Continuous (slide T ha lt) := by
  have time : Continuous (fun w : unitInterval × W T r => w.1.val) := continuous_subtype_val.comp continuous_fst
  have height : Continuous (fun w : unitInterval × W T r => ‖(uv T w.2).2‖) :=
    ((cont_uv T (r:=r)).snd.norm.comp continuous_snd)
  exact ((continuous_const.sub time).mul continuous_const).add (time.mul height)

private theorem point_cont {Y : Type} [TopologicalSpace Y] (p : C(Y,S × Circle)) (v : C(Y,ℝ)) {r : ℝ}
    (pos : ∀ y, 0<v y) (lt : ∀ y, v y<r) : Continuous (fun y => point T (p y) (v y) (pos y) (lt y)) := by
  apply Continuous.subtype_mk
  apply T.continuous_chart.comp
  change Continuous (fun y => ((p y).1,v y • ((p y).2:ℂ)))
  fun_prop

def equivalence {r a : ℝ} (ha : 0<a) (lt : a<r) : W T r ≃ₕ S × Circle where
  toFun := project T r
  invFun := slice T a ha lt
  left_inv := ⟨{
    toFun := fun w => point T (project T r w.2) (slide T ha lt w) (slide_mem T ha lt w).1 (slide_mem T ha lt w).2
    continuous_toFun := point_cont T ((project T r).comp ContinuousMap.snd) ⟨slide T ha lt,slide_cont T ha lt⟩ _ _
    map_zero_left p := by apply Subtype.ext; simp [point,slide,slice]
    map_one_left p := by
      apply Subtype.ext
      change T.chart (_,slide T ha lt (1,p) • (angular T p).val)=p.val
      simpa [slide,angular,norm_ne_zero_iff.mpr (nz T p),project] using T.chart.right_inv (coord T p).2 }⟩
  right_inv := by
    have h : (project T r).comp (slice T a ha lt)=ContinuousMap.id _ :=
      ContinuousMap.ext (project_slice T ha lt)
    rw [h]

theorem project_inclusion {r s : ℝ} (h : r≤s) (x : W T r) :
    project T s ((ContinuousMap.inclusion (inter_subset_inter_right _ (tube_mono T h))) x)=project T r x := rfl

end Polar
variable {X : ClosedOriented 4} (F : SurfaceIn X) (T : ProductTube F.parametrization)

def polarClass (r : ℝ) (hr : 0<r) : Homology 3 (F.surface.carrier × Circle) :=
  (integralHomology 3).map (TopCat.ofHom (Polar.project T r))
    (boundaryClass F _ (Polar.tube_open T r) (Polar.tube_inc T hr))

theorem polarClass_mono {r s : ℝ} (hr : 0<r) (hs : 0<s) (le : r≤s) :
    polarClass F T r hr=polarClass F T s hs := by
  let i := onOverlap F F (Polar.tube T r) (Polar.tube T s) (.refl _) (.refl _) (fun _ => rfl) (Polar.tube_mono T le)
  have e := naturality F F _ (Polar.tube_open T r) (Polar.tube_inc T hr) _ (Polar.tube_open T s) (Polar.tube_inc T hs)
    (.refl _) (.refl _) (fun _ => rfl) (preserves_id X) (Polar.tube_mono T le)
  change _ = (integralHomology 3).map (TopCat.ofHom (Polar.project T s)) _
  rw [←e]
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((integralHomology 3).map_comp
    (TopCat.ofHom i) (TopCat.ofHom (Polar.project T s)))) _)

theorem polarClass_eq {r s : ℝ} (hr : 0<r) (hs : 0<s) : polarClass F T r hr=polarClass F T s hs :=
  (le_total r s).elim (polarClass_mono F T hr hs) (fun h => (polarClass_mono F T hs hr h).symm)

theorem polarClass_sphere_nonzero (o : Orientation 4 (StandardSphere 4))
    (F : SurfaceIn (roundSphere 4 (by decide) o)) (T : ProductTube F.parametrization) (r : ℝ) (hr : 0<r) :
    polarClass F T r hr≠0 := by
  rw [polarClass_eq F T hr one_pos]
  let e := Seed.WallHomology.homotopyIso (Polar.equivalence T (a:=1/2) (by norm_num) (r:=1) (by norm_num)) 3
  intro bad
  apply tube_sphere_nonzero o F T
  apply e.toLinearEquiv.injective
  exact bad.trans e.toLinearEquiv.map_zero.symm

end EmbeddedSurfaces.Geometry.MeridianBoundary
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.Polar.equivalence
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.polarClass_eq
#print axioms EmbeddedSurfaces.Geometry.MeridianBoundary.polarClass_sphere_nonzero
