import IXSilverProjective

/-! The interior of the compact radius-one knot exterior is homeomorphic to
the open complement, by an explicit radial change which fixes radii ≥ 2. -/
noncomputable section
open Function Set Topology Filter
namespace EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
namespace TubeInterior
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : S → X}

private abbrev region (T : ProductTube f) (a : ℝ) : Set X :=
  (T.chart '' (univ ×ˢ Metric.closedBall (0:ℂ) a))ᶜ

private theorem inside (T : ProductTube f) (a : ℝ) (s : S) (z : ℂ) :
    T.chart (s,z) ∈ region T a ↔ a<‖z‖ := by
  have src (v : S × ℂ) : v ∈ T.chart.source := T.full ▸ mem_univ _
  constructor
  · intro h
    by_contra! h'
    exact h ⟨(s,z),⟨mem_univ _,by simpa using h'⟩,rfl⟩
  · rintro hz ⟨v,hv,eq⟩
    have := T.chart.injOn (src v) (src (s,z)) eq
    exact (not_le.mpr hz) (by simpa [this] using hv.2)

private theorem zero_region (T : ProductTube f) : region T 0=(range f)ᶜ := by
  apply congrArg compl
  ext x
  constructor
  · rintro ⟨⟨s,z⟩,⟨_,hz⟩,rfl⟩
    have h : z=0 := by simpa using hz
    subst z
    exact ⟨s,(T.zero s).symm⟩
  · rintro ⟨s,rfl⟩
    exact ⟨(s,0),⟨mem_univ _,by simp⟩,T.zero s⟩

private theorem outside_open [CompactSpace S] [T2Space X] (T : ProductTube f) (a : ℝ) :
    IsOpen (region T a) :=
  (((isCompact_univ.prod (isCompact_closedBall (0:ℂ) a)).image T.continuous_chart).isClosed).isOpen_compl

private theorem one_region [CompactSpace S] [T2Space X] (T : ProductTube f) :
    region T 1=interior T.exterior := by
  change _=interior T.interiorᶜ
  rw [interior_compl]
  apply congrArg compl
  have eqn : T.interior=T.chart '' (univ ×ˢ Metric.ball (0:ℂ) 1) := by
    unfold ProductTube.interior
    apply congrArg (T.chart '' ·)
    ext v
    simp [Metric.mem_ball]
  rw [eqn]
  apply le_antisymm
  · rw [← closure_ball (0:ℂ) (by norm_num : (1:ℝ)≠0),← closure_univ (X:=S),← closure_prod_eq]
    simpa only [closure_univ] using (image_closure_subset_closure_image T.continuous_chart (s:=univ ×ˢ Metric.ball (0:ℂ) 1))
  · apply closure_minimal
    · exact image_mono (prod_mono_right Metric.ball_subset_closedBall)
    · exact ((isCompact_univ.prod (isCompact_closedBall (0:ℂ) 1)).image T.continuous_chart).isClosed

private def radialMap (T : ProductTube f) (a b : ℝ) (F : ℂ → ℂ)
    (safe : ∀z, a<‖z‖ → b<‖F z‖) (x : region T a) : region T b := by
  classical
  by_cases h : x.val ∈ T.chart.target
  · let v := T.chart.symm x.val
    have hp : T.chart v=x.val := T.chart.right_inv h
    have hx : a<‖v.2‖ := (inside T a ..).mp (hp ▸ x.property)
    exact ⟨T.chart (v.1,F v.2),(inside T b ..).mpr (safe _ hx)⟩
  · exact ⟨x.val,fun ⟨v,_,he⟩ => h (he ▸ T.chart.map_source (T.full ▸ mem_univ v))⟩

private theorem radialMap_on (T : ProductTube f) {a b : ℝ} (F) (safe) (x : region T a)
    (h : x.val ∈ T.chart.target) :
    ((radialMap T a b F safe x).val) = T.chart ((T.chart.symm x.val).1,F (T.chart.symm x.val).2) := by
  classical
  simp [radialMap,h]

private theorem radialMap_off (T : ProductTube f) {a b : ℝ} (F) (safe) (x : region T a)
    (h : x.val ∉ T.chart.target) : (radialMap T a b F safe x).val=x.val := by
  classical
  simp [radialMap,h]

private theorem radial_cont [CompactSpace S] [T2Space X] (T : ProductTube f) {a b : ℝ}
    (F) (safe) (cont : ∀z, a<‖z‖ → ContinuousAt F z) (fix : ∀z, 2≤‖z‖ → F z=z) :
    Continuous (radialMap T a b F safe) := by
  apply continuous_induced_rng.mpr
  apply continuous_iff_continuousAt.mpr
  intro x
  have valC := continuous_subtype_val (p:=fun x => x∈region T a)
  by_cases h : x.val∈T.chart.target
  · have c := (T.chart.symm.continuousOn.continuousAt (T.chart.open_target.mem_nhds h)).comp (x:=x) valC.continuousAt
    have hp := (inside T a (T.chart.symm x.val).1 (T.chart.symm x.val).2).mp
      (show T.chart (T.chart.symm x.val)∈region T a from by rw [T.chart.right_inv h]; exact x.property)
    apply (T.continuous_chart.continuousAt.comp (x:=x) (c.fst.prodMk ((cont _ hp).comp (x:=x) c.snd))).congr_of_eventuallyEq
    filter_upwards [valC.continuousAt (T.chart.open_target.mem_nhds h)] with w hw
    exact radialMap_on T F safe w hw
  · have ho : x.val∈region T 2 := by rintro ⟨v,_,eq⟩; exact h (eq ▸ T.chart.map_source (T.full ▸ mem_univ v))
    apply valC.continuousAt.congr_of_eventuallyEq
    filter_upwards [valC.continuousAt ((outside_open T 2).mem_nhds ho)] with w hw
    by_cases hc : w.val∈T.chart.target
    · have eq := T.chart.right_inv hc
      have hp := (inside T 2 (T.chart.symm w.val).1 (T.chart.symm w.val).2).mp (by rw [Prod.mk.eta,T.chart.right_inv hc]; exact hw)
      rw [Function.comp_apply,radialMap_on T F safe w hc,fix _ hp.le]
      exact eq
    · exact radialMap_off T F safe w hc

private theorem radial_inverse (T : ProductTube f) {a b : ℝ} (F G) (safe back)
    (inv : ∀z, a<‖z‖ → G (F z)=z) :
    LeftInverse (radialMap T b a G back) (radialMap T a b F safe) := by
  intro x
  apply Subtype.ext
  let y := radialMap T a b F safe x
  change (radialMap T b a G back y).val=x.val
  by_cases h : x.val∈T.chart.target
  · have ey : y.val=T.chart ((T.chart.symm x.val).1,F (T.chart.symm x.val).2) := radialMap_on T F safe _ h
    have src (v : S × ℂ) : v∈T.chart.source := T.full ▸ mem_univ _
    have hy : y.val ∈ T.chart.target := ey ▸ T.chart.map_source (src _)
    have eq := T.chart.right_inv h
    have hp := (inside T a (T.chart.symm x.val).1 (T.chart.symm x.val).2).mp (by rw [Prod.mk.eta,T.chart.right_inv h]; exact x.property)
    rw [radialMap_on T G back y hy,ey,T.chart.left_inv (src _),inv _ hp]
    exact eq
  · have ey : y.val=x.val := radialMap_off T F safe x h
    exact (radialMap_off T G back y (ey ▸ h)).trans ey

private def expand (z : ℂ) : ℂ := max 1 (1/2 + 1/‖z‖) • z
private def squeeze (z : ℂ) : ℂ := min 1 (2 - 2/‖z‖) • z

private theorem expand_norm {z : ℂ} (h : 0<‖z‖) : ‖expand z‖=max ‖z‖ (1+‖z‖/2) := by
  rw [expand,norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_trans zero_le_one (le_max_left ..)),max_mul_of_nonneg _ _ h.le,one_mul]
  congr 1
  field_simp
  ring
private theorem squeeze_norm {z : ℂ} (h : 1<‖z‖) : ‖squeeze z‖=min ‖z‖ (2*‖z‖-2) := by
  have hp : 0<‖z‖ := zero_lt_one.trans h
  have hn : 0≤2-2/‖z‖ := by apply sub_nonneg.mpr; rw [div_le_iff₀ hp]; linarith
  rw [squeeze,norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one hn),min_mul_of_nonneg _ _ hp.le,one_mul]
  congr 1
  field_simp
private theorem expanded (z : ℂ) (h : 0<‖z‖) : 1<‖expand z‖ := by
  rw [expand_norm h]
  exact (by linarith : 1<1+‖z‖/2).trans_le (le_max_right ..)
private theorem squeezed (z : ℂ) (h : 1<‖z‖) : 0<‖squeeze z‖ := by rw [squeeze_norm h]; exact lt_min (by linarith) (by linarith)
private theorem expand_fix (z : ℂ) (h : 2≤‖z‖) : expand z=z := by
  have one : 1/‖z‖≤1/2 := (div_le_iff₀ (by linarith : 0<‖z‖)).mpr (by linarith)
  rw [expand,max_eq_left (by linarith : 1/2+1/‖z‖≤1),one_smul]
private theorem squeeze_fix (z : ℂ) (h : 2≤‖z‖) : squeeze z=z := by
  have one : 2/‖z‖≤1 := (div_le_iff₀ (by linarith : 0<‖z‖)).mpr (by linarith)
  simp [squeeze,min_eq_left (by linarith : 1≤2-2/‖z‖)]
private theorem squeeze_expand (z : ℂ) (hp : 0<‖z‖) : squeeze (expand z)=z := by
  by_cases h : 2≤‖z‖
  · rw [expand_fix z h,squeeze_fix z h]
  have ep : 0<1+‖z‖/2 := by positivity
  have en := expand_norm hp
  rw [max_eq_right (by linarith : ‖z‖≤1+‖z‖/2)] at en
  have f : 1≤1/2+1/‖z‖ := by
    have : 1/2≤1/‖z‖ := (le_div_iff₀ hp).mpr (by linarith)
    linarith
  have g : 2-2/(1+‖z‖/2)≤1 := by
    have : 1≤2/(1+‖z‖/2) := (le_div_iff₀ ep).mpr (by linarith)
    linarith
  rw [squeeze,en,min_eq_right g,expand,max_eq_right f,smul_smul]
  convert one_smul ℝ z using 2
  field_simp; ring
private theorem expand_squeeze (z : ℂ) (hp : 1<‖z‖) : expand (squeeze z)=z := by
  by_cases h : 2≤‖z‖
  · rw [squeeze_fix z h,expand_fix z h]
  have p : 0<‖z‖ := zero_lt_one.trans hp
  have ep : 0<2*‖z‖-2 := by linarith
  have en := squeeze_norm hp
  rw [min_eq_right (by linarith : 2*‖z‖-2≤‖z‖)] at en
  have f : 2-2/‖z‖≤1 := by
    have : 1≤2/‖z‖ := (le_div_iff₀ p).mpr (by linarith)
    linarith
  have g : 1≤1/2+1/(2*‖z‖-2) := by
    have : 1/2≤1/(2*‖z‖-2) := (le_div_iff₀ ep).mpr (by linarith)
    linarith
  rw [expand,en,max_eq_right g,squeeze,min_eq_right f,smul_smul]
  convert one_smul ℝ z using 2
  field_simp; ring

/-- Radial identification of the genuine open complement with the interior
of its compact exterior. -/
def homeomorph [CompactSpace S] [T2Space X] (T : ProductTube f) :
    OpenComplement f ≃ₜ interior T.exterior := by
  let e : region T 0 ≃ₜ region T 1 :=
    { toFun := radialMap T 0 1 expand expanded
      invFun := radialMap T 1 0 squeeze squeezed
      left_inv := radial_inverse T _ _ _ _ squeeze_expand
      right_inv := radial_inverse T _ _ _ _ expand_squeeze
      continuous_toFun := radial_cont T _ _ (fun z hz => (continuousAt_const.max (continuousAt_const.add (continuousAt_const.div continuousAt_id.norm hz.ne'))).smul continuousAt_id) expand_fix
      continuous_invFun := radial_cont T _ _ (fun z hz => (continuousAt_const.min (continuousAt_const.sub (continuousAt_const.div continuousAt_id.norm (zero_lt_one.trans hz).ne'))).smul continuousAt_id) squeeze_fix }
  exact ((Homeomorph.setCongr (zero_region T).symm).trans e).trans (Homeomorph.setCongr (one_region T))

end TubeInterior
end EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.SilverWhitten.TubeInterior.homeomorph
