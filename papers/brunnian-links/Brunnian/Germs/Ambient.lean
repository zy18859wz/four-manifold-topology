module

public import Brunnian.Germs.Converse
public import Brunnian.Links.OrientationHandles

/-!
# Comparing the ambient orientations of two tube charts

Evaluate an ambient four-form on the frame of a parametrized disk.
Nonvanishing follows from the local inverse at its center. Along a
smooth motion of a disk the value stays continuous and nonzero.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs
open Set Function Filter Topology KnotUnits Disks SurgeryOrientation
open scoped ContDiff

variable {X : Four} {A C : Region} {a b k : V → V}

/-- The signed volume of the four tangent vectors at the center. -/
def diskVolume (Ω : Orientation A) (a : V → V) : ℝ :=
  Ω.volume (a 0) (frame 4 a)

theorem axis_plane (i : Fin 4) : axis i ∈ plane 4 := by
  intro j hj
  simp [axis,show j.val ≠ i.val by omega]

theorem axis_disk (i : Fin 4) : ∀ᶠ t in 𝓝 (0 : ℝ), t • axis i ∈ disk 4 := by
  have c : Continuous (fun t : ℝ => squareSum 0 4 (t • axis i)) :=
    (Relative.continuous_sum 0 4).comp (by fun_prop)
  have e : squareSum 0 4 ((0 : ℝ) • axis i) < 1 := by simp [Stereo.sq4]
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds e)] with t ht
  exact ⟨plane_smul (axis_plane i) _,le_of_lt ht⟩

theorem diskVolume_congr (Ω : Orientation A) (h : EqOn a b (disk 4)) :
    diskVolume Ω a = diskVolume Ω b := by
  have e : frame 4 a = frame 4 b := by
    funext i
    have f : (fun t : ℝ => a (t • axis i)) =ᶠ[𝓝 0] (fun t => b (t • axis i)) :=
      (axis_disk i).mono (fun _ hx => h hx)
    exact f.deriv_eq
  rw [diskVolume,diskVolume,h zero_disk,e]

theorem axes_frame {D : V →L[ℝ] V} (d : DifferentialAt a (disk 4) 0 D) :
    frame 4 a = fun i => D (axis i) := by
  funext i
  have h : HasDerivAt (fun t : ℝ => t • axis i) (axis i) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (axis i)
  exact (d _ (by simp) h (axis_disk i)).deriv

theorem diskVolume_ne (Ω : Orientation X.pts) (ha : IsEmb a (disk 4) X.pts) :
    diskVolume Ω a ≠ 0 := by
  have z : (0 : V) ∈ int4 (disk 4) := inside_disk_iff.mpr ⟨zero_disk.1,by simp [Stereo.sq4]⟩
  obtain ⟨v,hv,nz⟩ := Ω.nonzero _ (ha.maps_inside X.manifold z)
  obtain ⟨D,_,d⟩ := ha.smooth.differential
  obtain ⟨U,_,u⟩ := Partner.relative_inside Subset.rfl (manifold_disk (n := 4) (by decide) (by decide))
  obtain ⟨W,p,w⟩ := ha.open_inside X.manifold
  have chart : IsDiff a (disk 4 ∩ U) (X.pts ∩ W) := by rw [← u]; exact ha.on_image inside_subset w
  have diff := d 0 zero_disk
  rw [diskVolume,axes_frame diff]
  apply detects_axis (z := 0) _ _ v _ nz
  intro i
  obtain ⟨q,hq,eq⟩ := diff.lift (u.le z) chart p (hv i)
  exact ⟨q,velocity_mono (X := disk 4) (fun _ h => h.1) hq,eq⟩

theorem frame_in_coordinates
    (d : DifferentiableAt ℝ (a ∘ write) 0) (i : Fin 4) :
    frame 4 a i = fderiv ℝ (a ∘ write) 0 (read (axis i)) := by
  have h : HasDerivAt (fun t : ℝ => t • read (axis i)) (read (axis i)) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (read (axis i))
  have e : ((a ∘ write) ∘ (fun t : ℝ => t • read (axis i))) =
      (fun t : ℝ => a (t • axis i)) := by
    funext t
    change a (write (read (t • axis i))) = _
    rw [write_read (plane_smul (axis_plane i) _)]
  have d' : HasFDerivAt (a ∘ write) (fderiv ℝ (a ∘ write) 0) ((0 : ℝ) • read (axis i)) := by
    rw [zero_smul]; exact d.hasFDerivAt
  have g := (d'.comp_hasDerivAt _ h).deriv
  rw [e] at g
  exact g

theorem volume_continuous (Ω : Orientation X.pts) {f : ℝ → V → V} {U : Set Space}
    (o : IsOpen U) (z : (0 : Space) ∈ U)
    (sm : SmoothOn (fun y : ℝ × Space => f y.1 (write y.2)) (Times ×ˢ U))
    (e : ∀ t ∈ Times, IsEmb (f t) (disk 4) X.pts) :
    ContinuousOn (fun t => diskVolume Ω (f t)) Times := by
  have c : ContinuousOn (fun t => f t 0) Times := by
    have h := sm.continuousOn.comp (show Continuous (fun t : ℝ => (t,(0 : Space))) from
      continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,z⟩)
    simpa only [comp_def,write_zero] using h
  have m : MapsTo (fun t => f t 0) Times (int4 X.pts) :=
    fun t ht => (e t ht).maps_inside X.manifold
      (inside_disk_iff.mpr ⟨zero_disk.1,by simp [Stereo.sq4]⟩)
  have g (i : Fin 4) : ContinuousOn (fun t => frame 4 (f t) i) Times := by
    apply (slice_derivative sm o z (read (axis i))).congr
    intro t ht
    exact frame_in_coordinates (a := f t)
      (((slice_smooth sm o ht).contDiffAt (o.mem_nhds z)).differentiableAt (by simp)) i
  unfold diskVolume
  simp_rw [form_expansion (Ω.volume _) (frame 4 _)]
  refine continuousOn_finsetSum _ fun r _ => ?_
  have h : ContinuousOn (fun t => ∏ i, frame 4 (f t) i (r i)) Times :=
    continuousOn_finsetProd _ fun i _ => (continuous_apply (r i)).comp_continuousOn (g i)
  exact h.smul ((Ω.continuous (fun i => Pi.basisFun ℝ _ (r i))).comp c m)

theorem slice_embedding (H : Motion true A C) {t : ℝ} (ht : t ∈ Times) :
    IsEmb (fun x => (H.F (t,x)).2) A A := by
  have i : SmoothOn (fun x : V => (t,x)) A :=
    .of_contDiff (contDiff_const.prodMk contDiff_id)
  have m : MapsTo (fun x : V => (t,x)) A (TrackSpace A) := fun _ h => ⟨ht,h⟩
  have p : MapsTo (fun x => (H.F (t,x)).2) A A := fun _ h => (H.forward.maps (m h)).2
  refine ⟨p,(SmoothOn.of_contDiff contDiff_snd).comp ((H.forward.smooth rfl).comp i m)
    (mapsTo_univ _ _),fun x => (H.G (t,x)).2,?_,?_⟩
  · intro x hx
    have e : H.F (t,x) = (t,(H.F (t,x)).2) := Prod.ext (H.forward.level _ (m hx)) rfl
    have r := H.left (m hx)
    change H.G (H.F (t,x)) = (t,x) at r
    rw [e] at r
    exact congrArg Prod.snd r
  · exact ((SmoothOn.of_contDiff contDiff_snd).comp ((H.backward.smooth rfl).comp i m)
      (mapsTo_univ _ _)).mono p.image_subset

/-- The motion can take place within any embedded region, for instance
the tube itself. The two endpoint parametrizations need only agree on
the given closed disk. -/
theorem volume_motion (Ω : Orientation X.pts) (H : Motion true A C)
    (hk : IsEmb k A X.pts) (ha : IsEmb a (disk 4) A)
    (e : EqOn (H.last ∘ a) b (disk 4)) :
    0 < diskVolume Ω (k ∘ a) * diskVolume Ω (k ∘ b) := by
  let f := fun (t : ℝ) (x : V) => k ((H.F (t,a x)).2)
  have emb (t) (ht : t ∈ Times) : IsEmb (f t) (disk 4) X.pts :=
    hk.comp ((slice_embedding H ht).comp ha)
  obtain ⟨U,o,z,j⟩ := small_disk
  have h : SmoothOn (a ∘ write) U := ha.smooth.comp (.of_contDiff write_smooth) j
  have r : SmoothOn (fun v : ℝ × Space => (H.F (v.1,a (write v.2))).2) (Times ×ˢ U) :=
    (SmoothOn.of_contDiff contDiff_snd).comp ((H.forward.smooth rfl).comp (with_time h)
      (fun _ i => ⟨i.1,ha.maps (j i.2)⟩)) (mapsTo_univ _ _)
  have s : SmoothOn (fun v : ℝ × Space => f v.1 (write v.2)) (Times ×ˢ U) :=
    hk.smooth.comp r (fun _ i => (slice_embedding H i.1).maps (ha.maps (j i.2)))
  have c := volume_continuous Ω o z s emb
  have nz (t) (ht : t ∈ Times) := diskVolume_ne Ω (emb t ht)
  have first : EqOn (f 0) (k ∘ a) (disk 4) := by
    intro x hx
    rw [show f 0 x = k ((H.F (0,a x)).2) by rfl,H.start _ (ha.maps hx)]
    rfl
  have last : EqOn (f 1) (k ∘ b) (disk 4) := fun _ hx => congrArg k (e hx)
  rw [← diskVolume_congr Ω first,← diskVolume_congr Ω last]
  have h₀ := nz 0 (left_mem_Icc.mpr zero_le_one)
  exact endpoint_positive (continuousOn_const.mul c) (mul_self_pos.mpr h₀)
    (fun t ht => mul_ne_zero h₀ (nz t ht))

variable {K L : Tubed X}

/-- A single full-dimensional test disk works simultaneously for
every choice of ambient volume form. -/
theorem sameSense_volume (h : SameSense K L) :
    ∃ c, IsEmb c (disk 4) cap ∧ ∀ Ω : Orientation X.pts,
      0 < diskVolume Ω (K.tube ∘ c) * diskVolume Ω (L.tube ∘ c) := by
  obtain ⟨c,H,j,e⟩ := h
  exact ⟨c,j,fun Ω => volume_motion Ω H (IsEmb.id _) (K.emb.comp j) e⟩

/-- Conversely, the parametrized disk theorem realizes compatible
ambient signs by an isotopy. -/
theorem sameSense_of_sign (D : Parametrized) {c : V → V} (hc : IsEmb c (disk 4) cap)
    (h : SameSign 4 X.pts (K.tube ∘ c) (L.tube ∘ c)) (cx : X.Closed) :
    SameSense K L := by
  have p := ordered (X := X) D (by decide)
    (a := fun _ : Unit => K.tube ∘ c) (b := fun _ : Unit => L.tube ∘ c)
  rw [Body.int_eq_of_closed cx] at p
  obtain ⟨_,_,_,H,e⟩ := p (system_one (K.emb.comp hc)) (system_one (L.emb.comp hc))
    (fun _ => h)
  exact ⟨c,H.relax (empty_subset _),hc,e ()⟩

theorem sameSense_iff_sign (D : Parametrized) (hx : X.pts = sphere 4) :
    SameSense K L ↔ ∃ c, IsEmb c (disk 4) cap ∧
      SameSign 4 X.pts (K.tube ∘ c) (L.tube ∘ c) := by
  constructor
  · intro h
    obtain ⟨c,hc,p⟩ := sameSense_volume h
    obtain ⟨Ω⟩ : Orientable X.pts := by rw [hx]; exact sphere_orientable
    exact ⟨c,hc,Ω.volume,Ω.continuous,Ω.nonzero,p Ω⟩
  · rintro ⟨c,hc,p⟩
    exact sameSense_of_sign D hc p (standard_round_inputs.closed hx)

end Brunnian.Germs
