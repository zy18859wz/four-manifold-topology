module

public import Formal.Tube

@[expose] public section
noncomputable section

namespace Niu

open Topology

theorem unitSphere_connected : IsPathConnected (Metric.sphere (0 : Euc3) 1) := by
  apply isPathConnected_sphere _ _ zero_le_one
  apply Module.one_lt_rank_of_one_lt_finrank
  rw [finrank_euclideanSpace]
  decide

abbrev UnitSphere3 := ↥(Metric.sphere (0 : Euc3) 1)

def north : UnitSphere3 :=
  ⟨_,unitSphere_connected.nonempty.choose_spec⟩

def wall (v : ℝ × UnitSphere3) : W :=
  (v.1,⟨v.2.val,Metric.sphere_subset_closedBall v.2.property⟩)

@[fun_prop] theorem continuous_wall : Continuous wall := by
  unfold wall
  fun_prop

theorem wall_eq (v : ℝ × UnitSphere3) : ‖(wall v).2.val‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right,wall] using v.2.property

def wp : W := wall (0,north)

theorem lift_exists (f : ↥Rel) : ∃ F : C(W,W), F wp = wp ∧ ∀ w,
    proj (F w) = f.val (proj w) := by
  let g : C(W,V) := ⟨f.val ∘ proj,f.val.continuous.comp continuous_proj⟩
  have h : proj wp = g wp := (rel_boundary f (proj wp) (wall_eq _)).symm
  obtain ⟨F,⟨h₀,h₁⟩,_⟩ := isCoveringMap_proj.existsUnique_continuousMap_lifts g wp wp h
  exact ⟨F,h₀,fun w => congrFun h₁ w⟩

def liftW (f : ↥Rel) : C(W,W) := (lift_exists f).choose

theorem liftW_wp (f : ↥Rel) : liftW f wp = wp := (lift_exists f).choose_spec.1

theorem proj_liftW (f : ↥Rel) (w : W) : proj (liftW f w) = f.val (proj w) :=
  (lift_exists f).choose_spec.2 w

theorem liftW_unique (f : ↥Rel) (g : W → W) (hc : Continuous g) (hw : g wp = wp)
    (h : ∀ w, proj (g w) = f.val (proj w)) : g = liftW f :=
  isCoveringMap_proj.eq_of_comp_eq hc (liftW f).continuous
    (funext fun w => (h w).trans (proj_liftW f w).symm) wp (hw.trans (liftW_wp f).symm)

theorem liftW_wall (f : ↥Rel) (v : ℝ × UnitSphere3) : liftW f (wall v) = wall v := by
  have : PreconnectedSpace UnitSphere3 :=
    isPreconnected_iff_preconnectedSpace.mp unitSphere_connected.isConnected.isPreconnected
  have h : (liftW f) ∘ wall = wall := by
    apply isCoveringMap_proj.eq_of_comp_eq ((liftW f).continuous.comp continuous_wall)
      continuous_wall _ (0,north) (liftW_wp f)
    funext p
    exact (proj_liftW f (wall p)).trans (rel_boundary f (proj (wall p)) (wall_eq p))
  exact congrFun h v

theorem liftW_boundary (f : ↥Rel) (w : W) (h : ‖w.2.val‖ = 1) : liftW f w = w :=
  liftW_wall f (w.1,⟨w.2.val, by simpa only [Metric.mem_sphere,dist_zero_right] using h⟩)

theorem liftW_one (w : W) : liftW 1 w = w :=
  congrFun (liftW_unique 1 id continuous_id rfl fun _ => rfl).symm w

theorem liftW_mul (f g : ↥Rel) (w : W) : liftW (f * g) w = liftW f (liftW g w) := by
  have h := liftW_unique (f*g) (liftW f ∘ liftW g)
    ((liftW f).continuous.comp (liftW g).continuous)
    (by simp only [Function.comp_apply, liftW_wp]) (by
      intro z
      rw [Function.comp_apply,proj_liftW,proj_liftW]
      rfl)
  exact congrFun h.symm w

def translateW (n : ℤ) (w : W) : W := (w.1+n,w.2)

theorem proj_translateW (n : ℤ) (w : W) : proj (translateW n w) = proj w :=
  (proj_eq_iff _ _).mpr ⟨n,rfl⟩

theorem liftW_periodic (f : ↥Rel) (n : ℤ) (w : W) :
    liftW f (translateW n w) = translateW n (liftW f w) := by
  have hc : Continuous (translateW n) := by unfold translateW; fun_prop
  have h : (liftW f) ∘ translateW n = translateW n ∘ liftW f := by
    apply isCoveringMap_proj.eq_of_comp_eq ((liftW f).continuous.comp hc)
      (hc.comp (liftW f).continuous) _ wp
    · simp only [Function.comp_apply,liftW_wp]
      exact liftW_boundary f (translateW n wp) (wall_eq _)
    · funext p
      simp only [Function.comp_apply,proj_liftW,proj_translateW]
  exact congrFun h w

def asW (z : Strip) (hz : ‖z.2‖ ≤ 1) : W :=
  (z.1,⟨z.2, by simpa only [Metric.mem_closedBall,dist_zero_right] using hz⟩)

def liftStrip (f : ↥Rel) (z : Strip) : Strip :=
  if hz : ‖z.2‖ ≤ 1 then inc (liftW f (asW z hz)) else z

theorem liftStrip_inc (f : ↥Rel) (w : W) : liftStrip f (inc w) = inc (liftW f w) := by
  rw [liftStrip,dite_eq_left (show ‖(inc w).2‖ ≤ 1 from disk_le _)]
  rfl

theorem liftStrip_exterior (f : ↥Rel) (z : Strip) (h : 1 ≤ ‖z.2‖) : liftStrip f z = z := by
  rcases eq_or_lt_of_le h with he|hl
  · rw [liftStrip,dite_eq_left he.ge,liftW_boundary f (asW z he.ge) he.symm]
    rfl
  · rw [liftStrip,dite_eq_right hl.not_ge]

theorem continuous_liftStrip (f : ↥Rel) : Continuous (liftStrip f) := by
  let S := {z : Strip | ‖z.2‖ ≤ 1}
  let T := {z : Strip | 1 ≤ ‖z.2‖}
  have hs : IsClosed S := isClosed_le continuous_snd.norm continuous_const
  have ht : IsClosed T := isClosed_le continuous_const continuous_snd.norm
  have hU : S ∪ T = Set.univ := Set.eq_univ_of_forall fun z => le_total ‖z.2‖ 1
  have hS : ContinuousOn (liftStrip f) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : S → W := fun z => asW z.val z.property
    have hg : Continuous g := by unfold g asW; fun_prop
    have he : S.domRestrict (liftStrip f) = inc ∘ liftW f ∘ g := by
      funext z
      exact liftStrip_inc f (g z)
    rw [he]
    exact continuous_inc.comp ((liftW f).continuous.comp hg)
  have hT : ContinuousOn (liftStrip f) T :=
    continuous_id.continuousOn.congr fun z hz => liftStrip_exterior f z hz
  exact continuousOn_univ.mp (hU ▸ hS.union_of_isClosed hT hs ht : ContinuousOn _ Set.univ)

theorem strip_cases (z : Strip) : (∃ w : W, z = inc w) ∨ 1 ≤ ‖z.2‖ := by
  by_cases hz : ‖z.2‖ ≤ 1
  · exact Or.inl ⟨asW z hz,rfl⟩
  · exact Or.inr (le_of_not_ge hz)

theorem liftStrip_mul (f g : ↥Rel) (z : Strip) :
    liftStrip (f * g) z = liftStrip f (liftStrip g z) := by
  rcases strip_cases z with ⟨w,rfl⟩|hz
  · simp only [liftStrip_inc,liftW_mul]
  · rw [liftStrip_exterior _ z hz,liftStrip_exterior _ z hz,liftStrip_exterior _ z hz]

theorem liftStrip_one (z : Strip) : liftStrip 1 z = z := by
  rcases strip_cases z with ⟨w,rfl⟩|hz
  · simp only [liftStrip_inc,liftW_one]
  · exact liftStrip_exterior _ z hz

def preferred : ↥Rel →* (Strip ≃ₜ Strip) where
  toFun f := {
    toFun := liftStrip f
    invFun := liftStrip f⁻¹
    left_inv := by intro z; rw [← liftStrip_mul,inv_mul_cancel,liftStrip_one]
    right_inv := by intro z; rw [← liftStrip_mul,mul_inv_cancel,liftStrip_one]
    continuous_toFun := continuous_liftStrip f
    continuous_invFun := continuous_liftStrip f⁻¹ }
  map_one' := Homeomorph.ext liftStrip_one
  map_mul' f g := Homeomorph.ext (liftStrip_mul f g)

theorem preferred_inc (f : ↥Rel) (w : W) :
    preferred f (inc w) = inc (liftW f w) := liftStrip_inc f w

theorem preferred_exterior (f : ↥Rel) (z : Strip) (h : 1 ≤ ‖z.2‖) :
    preferred f z = z := liftStrip_exterior f z h

theorem preferred_periodic (f : ↥Rel) (x : ℝ) (v : Euc3) (m : ℤ) :
    preferred f (x+m,v) = preferred f (x,v) + ((m:ℝ),0) := by
  by_cases hv : ‖v‖ ≤ 1
  · let w := asW (x,v) hv
    change preferred f (inc (translateW m w)) = preferred f (inc w) + _
    rw [preferred_inc, preferred_inc, liftW_periodic]
    simp [inc,translateW]
  · rw [preferred_exterior f (x+m,v) (le_of_not_ge hv),
        preferred_exterior f (x,v) (le_of_not_ge hv)]
    simp

theorem preferred_injective : Function.Injective preferred := by
  intro f g h
  apply Subtype.ext
  apply Homeomorph.ext
  intro v
  obtain ⟨w,rfl⟩ := proj_surjective v
  rw [← proj_liftW, ← proj_liftW]
  apply congrArg proj
  apply inc_injective
  rw [← preferred_inc,← preferred_inc,h]

theorem proj_prod_left {X : Type*} [TopologicalSpace X] :
    IsQuotientMap (Prod.map (id : X → X) proj) :=
  ((Homeomorph.refl X).isOpenMap.prodMap isOpenMap_proj).isQuotientMap
    (continuous_id.prodMap continuous_proj) (Function.surjective_id.prodMap proj_surjective)

theorem rel_continuous_of_preferred {X : Type*} [TopologicalSpace X] {f : X → ↥Rel}
    (hc : Continuous (fun p : X × Strip => preferred (f p.1) p.2)) :
    Continuous (fun p : X × V => (f p.1).val p.2) := by
  apply (proj_prod_left (X := X)).continuous_iff.mpr
  have he : (fun p : X × V => (f p.1).val p.2) ∘ Prod.map id proj =
      proj ∘ (fun p : X × W => liftW (f p.1) p.2) := by
    funext p
    exact (proj_liftW _ _).symm
  rw [he]
  apply continuous_proj.comp
  have h' : Continuous (fun p : X × W => inc (liftW (f p.1) p.2)) := by
    let c : X × W → X × Strip := fun p => (p.1,inc p.2)
    have cc : Continuous c := continuous_fst.prodMk (continuous_inc.comp continuous_snd)
    have e : (fun p : X × W => inc (liftW (f p.1) p.2)) =
        (fun p : X × Strip => preferred (f p.1) p.2) ∘ c :=
      funext fun p => (preferred_inc (f p.1) p.2).symm
    rw [e]
    exact hc.comp cc
  exact h'.fst.prodMk (h'.snd.subtype_mk (fun p => (liftW (f p.1) p.2).2.property))

namespace StripDescent

/-- Extension by identity and commutation with all integral translates. -/
structure Compatible (F : Strip ≃ₜ Strip) : Prop where
  fixed : ∀ z, 1 ≤ ‖z.2‖ → F z = z
  shifts : ∀ (x : ℝ) (v : Euc3) (m : ℤ), F (x+m,v) = F (x,v) + ((m:ℝ),0)

variable {F : Strip ≃ₜ Strip}

theorem Compatible.inv (h : Compatible F) : Compatible F.symm where
  fixed z hz := F.symm_apply_eq.mpr (h.fixed z hz).symm
  shifts x v m := by
    apply F.injective
    rw [F.apply_symm_apply]
    let w := F.symm (x,v)
    change (x+m,v) = F (w.1+m,w.2+0)
    rw [add_zero,h.shifts]
    change (x+m,v) = F (F.symm (x,v)) + _
    simp

theorem Compatible.maps (h : Compatible F) (w : W) : ‖(F (inc w)).2‖ ≤ 1 := by
  by_contra! hn
  have he := h.inv.fixed _ hn.le
  rw [F.symm_apply_apply] at he
  rw [← he] at hn
  exact hn.not_ge (disk_le _)

def restrict (h : Compatible F) : C(W,W) where
  toFun w := asW (F (inc w)) (h.maps w)
  continuous_toFun := by unfold asW; fun_prop

theorem inc_restrict (h : Compatible F) (w : W) : inc (restrict h w) = F (inc w) := rfl

theorem restrict_left (h : Compatible F) (w : W) : restrict h.inv (restrict h w) = w := by
  apply inc_injective
  rw [inc_restrict,inc_restrict,F.symm_apply_apply]

theorem restrict_shift (h : Compatible F) (w : W) (m : ℤ) :
    restrict h (translateW m w) = translateW m (restrict h w) := by
  apply inc_injective
  rw [inc_restrict]
  change F (w.1+m,w.2.val) = ((F (inc w)).1 + m,(F (inc w)).2)
  rw [h.shifts]
  exact Prod.ext rfl (add_zero _)

def evaluate (h : Compatible F) : C(W,V) :=
  ⟨proj ∘ restrict h,continuous_proj.comp (restrict h).continuous⟩

theorem factors (h : Compatible F) : Function.FactorsThrough (evaluate h) proj := by
  intro x y he
  obtain ⟨m,rfl⟩ := (proj_eq_iff x y).mp he
  change proj (restrict h (translateW m y)) = proj (restrict h y)
  rw [restrict_shift, proj_translateW]

def projC : C(W,V) := ⟨proj,continuous_proj⟩

theorem quotientC : IsQuotientMap projC := isQuotientMap_proj

def down (h : Compatible F) : C(V,V) := quotientC.lift (evaluate h) (factors h)

theorem down_proj (h : Compatible F) (w : W) : down h (proj w) = proj (restrict h w) :=
  DFunLike.congr_fun (quotientC.lift_comp (evaluate h) (factors h)) w

theorem down_left (h : Compatible F) (v : V) : down h.inv (down h v) = v := by
  obtain ⟨w,rfl⟩ := proj_surjective v
  rw [down_proj,down_proj,restrict_left]

theorem restrict_fixed (h : Compatible F) (w : W) (hw : ‖w.2.val‖ = 1) :
    restrict h w = w :=
  inc_injective (h.fixed (inc w) hw.ge)

def rel (h : Compatible F) : ↥Rel :=
  ⟨{ toFun := down h
     invFun := down h.inv
     left_inv := down_left h
     right_inv := down_left h.inv
     continuous_toFun := (down h).continuous
     continuous_invFun := (down h.inv).continuous },by
    intro v hv
    obtain ⟨w,rfl⟩ := proj_surjective v
    change down h (proj w) = _
    rw [down_proj, restrict_fixed h w hv]⟩

theorem preferred_rel (h : Compatible F) : preferred (rel h) = F := by
  have e := liftW_unique (rel h) (restrict h) (restrict h).continuous
    (restrict_fixed h wp (wall_eq _)) (fun w => (down_proj h w).symm)
  apply Homeomorph.ext
  intro z
  rcases strip_cases z with ⟨w,rfl⟩|hz
  · rw [preferred_inc,← e,inc_restrict]
  · rw [preferred_exterior _ _ hz,h.fixed _ hz]

end StripDescent

end Niu
