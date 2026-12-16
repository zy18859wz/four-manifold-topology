module

public import Brunnian.Germs.Direct

/-!
# Orientation invariance under a smooth motion of the pair

In the tube the moving center stays on the sphere. Each derivative has
full rank by smooth reconstruction of the initial chart. The two diagonal
blocks are therefore nonsingular, even when the normal plane is sheared.
Their signs persist by continuity up to the endpoints of the motion.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Germs
open Set Function Filter Topology KnotUnits Stereo
open scoped ContDiff

theorem determinant_ne_zero {A : Block} (h : Injective A) : determinant A ≠ 0 := by
  intro p
  let a := A (1,0)
  let b := A (0,1)
  have det : a.1 * b.2 - b.1 * a.2 = 0 := p
  have column (x y : ℝ) : A (x,y) = x • a + y • b := by
    unfold a b
    rw [← map_smul,← map_smul,← map_add]
    simp [Prod.smul_mk]
  have u : (b.1,-a.1) = (0 : Axis) := by
    apply h
    rw [column,map_zero]
    apply Prod.ext
    · change b.1 * a.1 + -a.1 * b.1 = 0
      ring
    · change b.1 * a.2 + -a.1 * b.2 = 0
      linear_combination -det
  have v : (b.2,-a.2) = (0 : Axis) := by
    apply h
    rw [column,map_zero]
    apply Prod.ext
    · change b.2 * a.1 + -a.2 * b.1 = 0
      linear_combination det
    · change b.2 * a.2 + -a.2 * b.2 = 0
      ring
  have bz : b = 0 := by
    have e₁ := congrArg Prod.fst u
    have e₂ := congrArg Prod.fst v
    exact Prod.ext e₁ e₂
  have e : ((0,1) : Axis) = 0 := h (bz.trans (map_zero A).symm)
  exact one_ne_zero (congrArg Prod.snd e : (1 : ℝ) = 0)

theorem blocks_nonsingular {L : Op} (inj : Injective L) (plane : ∀ v, (L (0,v)).1 = 0) :
    determinant (normal L) ≠ 0 ∧ determinant (tangent L) ≠ 0 := by
  have ti : Injective (tangent L) := by
    intro u v e
    have q : L (0,u) = L (0,v) := Prod.ext ((plane u).trans (plane v).symm) e
    exact congrArg Prod.snd (inj q)
  have ts : Surjective (tangent L) :=
    (LinearMap.injective_iff_surjective (f := (tangent L).toLinearMap)).mp ti
  refine ⟨determinant_ne_zero (injective_of_zero _ ?_),determinant_ne_zero ti⟩
  intro u hu
  obtain ⟨v,ev⟩ := ts (L (u,0)).2
  have e : L (u,0) = L (0,v) := Prod.ext (hu.trans (plane v).symm) ev.symm
  exact congrArg Prod.fst (inj e)

/-- A smooth recovery map on the relevant image is enough. No ambient
extension away from the image is part of the hypothesis. -/
theorem injective_of_recovery {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space → E} {g : E → F}
    {h : Space → F} {S : Set E} (d : DifferentiableAt ℝ f 0) (p : SmoothOn g S)
    (w : ∀ᶠ x in 𝓝 (0 : Space), f x ∈ S ∧ g (f x) = h x)
    (inj : Injective (fderiv ℝ h 0)) : Injective (fderiv ℝ f 0) := by
  obtain ⟨O,o,r,k,s,e⟩ := p _ w.self_of_nhds.1
  have eq : h =ᶠ[𝓝 0] k ∘ f := by
    filter_upwards [w,d.continuousAt.eventually (o.eventually_mem r)] with x hx he
    exact hx.2.symm.trans (e ⟨hx.1,he⟩)
  have dk := (s.contDiffAt (o.mem_nhds r)).differentiableAt (by simp)
  rw [eq.fderiv_eq,fderiv_comp _ dk d] at inj
  exact fun _ _ he => inj (congrArg (fderiv ℝ k (f 0)) he)

theorem derivative_plane {a : Space → Space} (d : DifferentiableAt ℝ a 0)
    (p : ∀ᶠ x in 𝓝 (0 : Space), x.1 = 0 → (a x).1 = 0) :
    ∀ v, (fderiv ℝ a 0 (0,v)).1 = 0 := by
  let i := ContinuousLinearMap.inr ℝ Axis Axis
  have hold : ∀ᶠ x in 𝓝 (0 : Axis), (a (i x)).1 = 0 := by
    filter_upwards [i.continuous.continuousAt.eventually
      (show ∀ᶠ x in 𝓝 (i 0), x.1 = 0 → (a x).1 = 0 by rw [map_zero]; exact p)]
      with x hx using hx rfl
  have z : HasFDerivAt (fun x => (a (i x)).1) (0 : Axis →L[ℝ] Axis) 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : Axis) (0 : Axis)).congr_of_eventuallyEq hold
  have e := (d.hasFDerivAt.fst.comp (0 : Axis) i.hasFDerivAt).unique z
  exact fun v => DFunLike.congr_fun e v

/-- Rotate the center to the first pole, project to four coordinates,
and recover the original germ with the graph chart. -/
theorem determinants_ne {f : Space → V} (d : DifferentiableAt ℝ f 0)
    (inj : Injective (fderiv ℝ f 0))
    (p : ∀ᶠ x in 𝓝 (0 : Space), f x ∈ cap ∧ (x.1 = 0 → f x ∈ belt)) :
    normalDet f ≠ 0 ∧ surfaceDet f ≠ 0 := by
  have hs : (1 : ℝ)^2 = 1 := one_pow _
  obtain ⟨a,b,e⟩ := turn_transitive hs (p.self_of_nhds.2 rfl)
  let g := undo a b ∘ f
  have dg : DifferentiableAt ℝ g 0 := (undo a b).differentiableAt.comp _ d
  have h₀ : g 0 = pt 0 0 1 0 0 := by
    have hc : localPoint 1 0 ∈ cap := (local_inside hs).self_of_nhds
    rw [pole hs] at hc
    rw [show g 0 = undo a b (f 0) by rfl,← e,undo_turn a b hc]
  let u := project ∘ g
  have du : DifferentiableAt ℝ u 0 := project.differentiableAt.comp _ dg
  have zu : u 0 = 0 := project_center h₀
  have ok : ∀ᶠ x in 𝓝 (0 : Space), 0 < g x 2 := by
    have hc : ContinuousAt (fun x => g x 2) 0 :=
      (continuous_apply _).continuousAt.comp dg.continuousAt
    exact hc.eventually (lt_mem_nhds (by change 0 < g 0 2; rw [h₀]; exact zero_lt_one))
  obtain ⟨T,o,z,r⟩ := small_disk
  have sm : SmoothOn (turn a b ∘ patch 1 ∘ write) T :=
    (turn_diff a b).smooth.comp ((patch_smooth _).comp (.of_contDiff write_smooth) r)
      ((patch_maps hs).comp r)
  have di : Injective (fderiv ℝ u 0) := by
    apply injective_of_recovery du sm _ inj
    filter_upwards [p,ok,du.continuousAt.eventually (o.eventually_mem (zu.symm ▸ z))] with x hx pos h
    refine ⟨h,?_⟩
    have hg : g x ∈ cap := undo_maps a b hx.1
    change turn a b (patch 1 (write (project (g x)))) = f x
    rw [patch_proj hs hg (by rwa [one_mul])]
    exact turn_undo a b hx.1
  have pl : ∀ v, (fderiv ℝ u 0 (0,v)).1 = 0 := by
    apply derivative_plane du
    filter_upwards [p] with x hx h
    change (2 * f x 0,2 * f x 1) = (0 : Axis)
    simp [(hx.2 h).2.1,(hx.2 h).2.2]
  obtain ⟨n,t⟩ := blocks_nonsingular di pl
  obtain ⟨rn,rt⟩ := undo_determinants d a b
  unfold u at n t
  rw [project_normal dg] at n
  rw [project_tangent dg h₀ hs,one_mul] at t
  rw [← rn,← rt]
  exact ⟨right_ne_zero_of_mul n,right_ne_zero_of_mul t⟩

variable {F : ℝ × Space → V} {U : Set Space}

theorem slice_smooth (sm : SmoothOn F (Times ×ˢ U)) (o : IsOpen U)
    {t : ℝ} (h : t ∈ Times) : ContDiffOn ℝ ∞ (fun x => F (t,x)) U :=
  smooth_open (sm.comp (.of_contDiff (contDiff_const.prodMk contDiff_id))
    (fun _ hx => ⟨h,hx⟩)) o

/-- The time domain is closed. Use a smooth local extension and
differentiate only in the spatial directions to include both end times. -/
theorem slice_derivative (sm : SmoothOn F (Times ×ˢ U)) (o : IsOpen U)
    (z : (0 : Space) ∈ U) (v : Space) :
    ContinuousOn (fun t => fderiv ℝ (fun x => F (t,x)) 0 v) Times := by
  intro t ht
  obtain ⟨W,w,h,G,g,e⟩ := sm _ (show (t,(0 : Space)) ∈ Times ×ˢ U from ⟨ht,z⟩)
  let c := fun u : ℝ => (u,(0 : Space))
  have hc : Continuous c := continuous_id.prodMk continuous_const
  have hg : ContinuousAt (fderiv ℝ G) (c t) :=
    (g.contDiffAt (w.mem_nhds h)).continuousAt_fderiv (by simp)
  have a : ContinuousAt (fun u => fderiv ℝ G (c u) (0,v)) t :=
    (hg.comp hc.continuousAt).clm_apply continuousAt_const
  have b (u : ℝ) (hu : u ∈ Times) (hw : c u ∈ W) :
      fderiv ℝ (fun x => F (u,x)) 0 v = fderiv ℝ G (c u) (0,v) := by
    let i := fun x : Space => (u,x)
    have ci : Continuous i := continuous_const.prodMk continuous_id
    have eq : (fun x => F (u,x)) =ᶠ[𝓝 (0 : Space)] G ∘ i := by
      filter_upwards [o.eventually_mem z,ci.continuousAt.eventually (w.eventually_mem hw)]
        with x hx hy using e ⟨⟨hu,hx⟩,hy⟩
    have d := (g.contDiffAt (w.mem_nhds hw)).differentiableAt (by simp)
    change DifferentiableAt ℝ G (i 0) at d
    have di := (hasFDerivAt_const (𝕜 := ℝ) u (0 : Space)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (0 : Space))
    rw [eq.fderiv_eq,show fderiv ℝ (G ∘ i) 0 = _ from (d.hasFDerivAt.comp _ di).fderiv]
    rfl
  apply a.continuousWithinAt.congr_of_eventuallyEq _ (b t ht h)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hc.continuousAt.preimage_mem_nhds (w.mem_nhds h))] with u hu hw using b u hu hw

theorem determinant_continuity (sm : SmoothOn F (Times ×ˢ U)) (o : IsOpen U)
    (z : (0 : Space) ∈ U) :
    ContinuousOn (fun t => normalDet (fun x => F (t,x))) Times ∧
    ContinuousOn (fun t => surfaceDet (fun x => F (t,x))) Times := by
  have dc (v : Space) (j : Fin 10) :
      ContinuousOn (fun t => fderiv ℝ (fun x => F (t,x)) 0 v j) Times :=
    (continuous_apply j).comp_continuousOn (slice_derivative sm o z v)
  have pc (j : Fin 10) : ContinuousOn (fun t => F (t,0) j) Times :=
    (continuous_apply j).comp_continuousOn
      (sm.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ ht => ⟨ht,z⟩))
  constructor
  · exact ((dc n₁ 0).mul (dc n₂ 1)).sub ((dc n₂ 0).mul (dc n₁ 1))
  · have cross (i j : Fin 10) := ((dc t₁ i).mul (dc t₂ j)).sub ((dc t₁ j).mul (dc t₂ i))
    exact (((pc 2).mul (cross 3 4)).sub ((pc 3).mul (cross 2 4))).add ((pc 4).mul (cross 2 3))

theorem endpoint_positive {u : ℝ → ℝ} (c : ContinuousOn u Times) (a : 0 < u 0)
    (nz : ∀ t ∈ Times, u t ≠ 0) : 0 < u 1 := by
  by_contra! h
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc' zero_le_one c (show (0 : ℝ) ∈ Icc (u 1) (u 0) from
    ⟨h,a.le⟩)
  exact nz t ht e

theorem signs_persist {s : ℝ} (sm : SmoothOn F (Times ×ˢ U)) (o : IsOpen U)
    (z : (0 : Space) ∈ U) (init : Signs s (fun x => F (0,x)))
    (inj : ∀ t ∈ Times, Injective (fderiv ℝ (fun x => F (t,x)) 0))
    (p : ∀ t ∈ Times, ∀ x ∈ U, F (t,x) ∈ cap ∧ (x.1 = 0 → F (t,x) ∈ belt)) :
    Signs s (fun x => F (1,x)) := by
  have n (t) (ht : t ∈ Times) := determinants_ne
    (((slice_smooth sm o ht).contDiffAt (o.mem_nhds z)).differentiableAt (by simp))
    (inj t ht) ((o.eventually_mem z).mono (p t ht))
  obtain ⟨a,b⟩ := determinant_continuity sm o z
  exact ⟨endpoint_positive a init.1 (fun t ht => (n t ht).1),
    endpoint_positive (continuousOn_const.mul b) init.2
      (fun t ht => mul_ne_zero (left_ne_zero_of_mul init.2.ne') (n t ht).2)⟩

variable {X : Four} {K : Tubed X} {b : V → V} {s : ℝ} {H : Motion true X.pts ∅}

theorem reference_rank (hs : s^2 = 1) : Injective (fderiv ℝ (project ∘ localPoint s) 0) := by
  apply injective_of_zero
  intro v h
  rw [differential hs] at h
  have l : (5 : ℝ) • v.1 = 0 := congrArg Prod.fst h
  have r : (4 : ℝ) • v.2 = 0 := congrArg Prod.snd h
  exact Prod.ext ((smul_eq_zero.mp l).resolve_left (by norm_num))
    ((smul_eq_zero.mp r).resolve_left (by norm_num))

theorem rank_in_motion (hs : s^2 = 1) {t : ℝ} (ht : t ∈ Times)
    {f : Space → V} (d : DifferentiableAt ℝ f 0)
    (p : ∀ᶠ x in 𝓝 (0 : Space), localPoint s x ∈ cap ∧ f x ∈ cap ∧
      K.tube (f x) = (H.F (t,K.tube (localPoint s x))).2) :
    Injective (fderiv ℝ f 0) := by
  obtain ⟨g,l,r⟩ := K.emb.inverse
  let k := fun y => (H.G (t,K.tube y)).2
  have sk : SmoothOn k cap := by
    have a : SmoothOn (fun y => (t,K.tube y)) cap :=
      (SmoothOn.of_contDiff (contDiff_const.prodMk contDiff_id)).comp
        K.emb.smooth (mapsTo_univ _ _)
    exact (SmoothOn.of_contDiff contDiff_snd).comp ((H.backward.smooth rfl).comp a
      (fun _ h => ⟨ht,K.emb.maps h⟩)) (mapsTo_univ _ _)
  let S := cap ∩ k ⁻¹' (K.tube '' cap)
  have recov : SmoothOn (project ∘ g ∘ k) S :=
    (SmoothOn.of_contDiff project.contDiff).comp
      (r.comp (sk.mono inter_subset_left) (fun _ h => h.2)) (mapsTo_univ _ _)
  apply injective_of_recovery d recov _ (reference_rank hs)
  filter_upwards [p] with x hx
  have h : (t,K.tube (localPoint s x)) ∈ TrackSpace X.pts := ⟨ht,K.emb.maps hx.1⟩
  have e : H.F (t,K.tube (localPoint s x)) = (t,K.tube (f x)) :=
    Prod.ext (H.forward.level _ h) hx.2.2.symm
  have q := H.left h
  rw [e] at q
  have w : k (f x) = K.tube (localPoint s x) := congrArg Prod.snd q
  refine ⟨⟨hx.2.1,_,hx.1,w.symm⟩,?_⟩
  rw [comp_apply,comp_apply,w,l hx.1]
  rfl

theorem with_time {f : Space → V} (sm : SmoothOn f U) :
    SmoothOn (fun z : ℝ × Space => (z.1,f z.2)) (Times ×ˢ U) := by
  intro z hz
  obtain ⟨W,w,h,g,k,e⟩ := sm _ hz.2
  exact ⟨univ ×ˢ W,isOpen_univ.prod w,⟨trivial,h⟩,fun x => (x.1,g x.2),
    contDiffOn_fst.prodMk (k.comp contDiffOn_snd (fun _ hx => hx.2)),
    fun _ hx => Prod.ext rfl (e ⟨hx.1.2,hx.2.2⟩)⟩

/-- A single neighborhood suffices along the entire compact time axis.
It is obtained from the relative openness of the image of the tube
interior, without choosing a path of rotations of the moving center. -/
theorem lift_in_tube (hs : s^2 = 1) (m : Preserves K H) :
    ∃ (A : Set Space) (F : ℝ × Space → V), IsOpen A ∧ (0 : Space) ∈ A ∧
      SmoothOn F (Times ×ˢ A) ∧ ∀ t ∈ Times, ∀ x ∈ A,
        localPoint s x ∈ cap ∧ F (t,x) ∈ cap ∧
        (x.1 = 0 → F (t,x) ∈ belt) ∧
        K.tube (F (t,x)) = (H.F (t,K.tube (localPoint s x))).2 := by
  obtain ⟨U,o,z,sm⟩ := local_smooth hs
  obtain ⟨T,sub,w,j⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds z) (reference_plane hs))
  let b := K.tube ∘ localPoint s
  have sb : SmoothOn b T :=
    K.emb.smooth.comp (fun _ h => ⟨U,o,(sub h).1,_,sm,fun _ _ => rfl⟩)
      (fun _ h => (sub h).2.1)
  let B := fun v : ℝ × Space => (H.F (v.1,b v.2)).2
  have sB : SmoothOn B (Times ×ˢ T) :=
    (SmoothOn.of_contDiff contDiff_snd).comp ((H.forward.smooth rfl).comp (with_time sb)
      (fun _ h => ⟨h.1,K.emb.maps (sub h.2).2.1⟩)) (mapsTo_univ _ _)
  have pin (t) (ht : t ∈ Times) (x) (hx : x ∈ T) (e : x.1 = 0) : B (t,x) ∈ K.knot := by
    have h : b x ∈ K.knot := ⟨_,(sub hx).2.2 e,rfl⟩
    exact (m t ht).le ⟨_,h,rfl⟩
  obtain ⟨O,p,a⟩ := K.emb.open_inside X.manifold
  obtain ⟨W,k,e⟩ := continuousOn_iff'.mp sB.continuousOn O p
  have axis : Times ×ˢ {(0 : Space)} ⊆ W := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change x = 0 at hx
    subst x
    have h : B (t,0) ∈ O :=
      (a.le (image_mono (Round.belt_inside standard_shapes.capFace) (pin t ht 0 j rfl))).2
    exact (e.le ⟨h,ht,j⟩).1
  obtain ⟨_,A,_,u,i,y,inc⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton k axis
  have hit : MapsTo B (Times ×ˢ (T ∩ A)) (K.tube '' cap) := by
    intro v hv
    have h : B v ∈ O := (e.ge ⟨inc ⟨i hv.1,hv.2.2⟩,hv.1,hv.2.1⟩).1
    have e' : (v.1,b v.2) ∈ TrackSpace X.pts := ⟨hv.1,K.emb.maps (sub hv.2.1).2.1⟩
    exact image_mono inside_subset (a.ge ⟨(H.forward.maps e').2,h⟩)
  obtain ⟨g,l,r⟩ := K.emb.inverse
  refine ⟨T ∩ A,g ∘ B,w.inter u,⟨j,y (mem_singleton _)⟩,
    r.comp (sB.mono (fun _ h => ⟨h.1,h.2.1⟩)) hit,?_⟩
  intro t ht x hx
  obtain ⟨v,hv,h⟩ := hit (show (t,x) ∈ Times ×ˢ (T ∩ A) from ⟨ht,hx⟩)
  have eq : g (B (t,x)) = v := by rw [← h,l hv]
  have c : (g ∘ B) (t,x) ∈ cap := by rw [comp_apply,eq]; exact hv
  have d : K.tube ((g ∘ B) (t,x)) = B (t,x) := (congrArg K.tube eq).trans h
  refine ⟨(sub hx.1).2.1,c,fun h' => ?_,d⟩
  apply (belt_test K.emb (show K.tube '' belt = K.knot by rfl) c).mp
  rw [d]
  exact pin t ht x hx.1 h'

/-- The converse does not need isotopy extension, compactness of the
ambient manifold, or even an embedding hypothesis on the cutting map. -/
theorem direct_of_oriented (hs : s^2 = 1) (h : OrientedBall s K b) : DirectBall s K b := by
  obtain ⟨H,W,w,y,m,e⟩ := h.sense
  obtain ⟨A,F,o,z,sm,q⟩ := lift_in_tube hs (show Preserves K H from m)
  have init : (fun x => F (0,x)) =ᶠ[𝓝 (0 : Space)] localPoint s := by
    filter_upwards [o.eventually_mem z] with x hx
    obtain ⟨a,c,_,d⟩ := q 0 (left_mem_Icc.mpr zero_le_one) x hx
    rw [H.start _ (K.emb.maps a)] at d
    exact K.emb.inj c a d
  have inits : Signs s (fun x => F (0,x)) := by
    have a := reference_signs hs
    rwa [Signs,normalDet,surfaceDet,init.eq_of_nhds,init.fderiv_eq]
  have inj (t) (ht : t ∈ Times) : Injective (fderiv ℝ (fun x => F (t,x)) 0) := by
    apply rank_in_motion (K := K) (H := H) hs ht
      (((slice_smooth sm o ht).contDiffAt (o.mem_nhds z)).differentiableAt (by simp))
    filter_upwards [o.eventually_mem z] with x hx
    obtain ⟨a,c,_,d⟩ := q t ht x hx
    exact ⟨a,c,d⟩
  have sg := signs_persist sm o z inits inj (by
    intro t ht x hx
    obtain ⟨_,c,d,_⟩ := q t ht x hx
    exact ⟨c,d⟩)
  refine ⟨h.cut,_,?_,sg⟩
  obtain ⟨T,p,r,j⟩ := small_disk
  have m₀ : write 0 ∈ W := by rwa [write_zero]
  have t₁ := right_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)
  refine ⟨A ∩ T ∩ write ⁻¹' W,(o.inter p).inter (w.preimage write_smooth.continuous),
    ⟨⟨z,r⟩,m₀⟩,(slice_smooth sm o t₁).mono (fun _ h => h.1.1),?_⟩
  intro x hx
  obtain ⟨_,c,_,d⟩ := q _ t₁ x hx.1.1
  exact ⟨c,d.trans (e ⟨hx.2,j hx.1.2⟩).symm⟩

theorem oriented_iff_direct (ext : SupportedMarkedIsotopyExtension) (cx : X.Closed)
    (hs : s^2 = 1) (hb : IsEmb b (disk 4) X.pts) :
    OrientedBall s K b ↔ DirectBall s K b :=
  ⟨direct_of_oriented hs,fun h => h.oriented ext cx hs hb⟩

end Brunnian.Germs
