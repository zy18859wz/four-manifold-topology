module

public import Formal.LocalSmooth
public import Formal.SmoothCore

@[expose] public section
noncomputable section
open Set ContDiff
open scoped Classical

namespace Niu

abbrev VCyl := unitInterval × V
abbrev WCyl := unitInterval × W
abbrev VCylMap := VCyl ≃ₜ VCyl

def cylProj (p : WCyl) : VCyl := (p.1, proj p.2)
def cylInc (p : WCyl) : StripCyl := (p.1.val, inc p.2)
def solidStrip : Set Strip := {z | ‖z.2‖ ≤ 1}
def solidCyl : Set StripCyl := Icc 0 1 ×ˢ solidStrip

def Bottom (Q : VCylMap) : Prop := ∀ v, Q (0,v) = (0,v)

namespace Bottom

variable {Q R : VCylMap}

theorem symm (b : Bottom Q) : Bottom Q.symm :=
  fun v => Q.symm_apply_eq.mpr (b v).symm

/-- Lift the spatial component from the fixed lower face. The time component
is read directly from Q and may change. -/
theorem hasLift (b : Bottom Q) :
    ∃ P : C(WCyl,WCyl), (∀ w, P (0,w) = (0,w)) ∧ ∀ p, cylProj (P p) = Q (cylProj p) := by
  let H : C(WCyl,VCyl) := ⟨Q ∘ cylProj, Q.continuous.comp
    (continuous_fst.prodMk (continuous_proj.comp continuous_snd))⟩
  let g : C(WCyl,V) := ⟨fun p => (H p).2, H.continuous.snd⟩
  let i := ContinuousMap.id W
  have he (w : W) : H (0,w) = (0,proj w) := b _
  have hz (w : W) : g (0,w) = proj (i w) := congrArg Prod.snd (he w)
  let K := isCoveringMap_proj.liftHomotopy g i hz
  refine ⟨⟨fun p => ((H p).1, K p), H.continuous.fst.prodMk K.continuous⟩, ?_, ?_⟩
  · intro w
    exact Prod.ext (congrArg (fun q : VCyl => q.1) (he w)) (isCoveringMap_proj.liftHomotopy_zero g i hz w)
  · intro p
    exact Prod.ext rfl (congrFun (isCoveringMap_proj.liftHomotopy_lifts g i hz) p)

def lift (b : Bottom Q) := b.hasLift.choose

theorem zero (b : Bottom Q) (w : W) : b.lift (0,w) = (0,w) := b.hasLift.choose_spec.1 w

theorem projects (b : Bottom Q) (p : WCyl) :
    cylProj (b.lift p) = Q (cylProj p) := b.hasLift.choose_spec.2 p

theorem unique {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → WCyl} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x, cylProj (f x) = cylProj (g x)) (x : X) (hx : f x = g x) :
    f = g := by
  have hh := isCoveringMap_proj.eq_of_comp_eq hf.snd hg.snd
    (funext fun y => congrArg Prod.snd (he y)) x (congrArg Prod.snd hx)
  exact funext fun y => Prod.ext (congrArg (fun q : VCyl => q.1) (he y)) (congrFun hh y)

theorem undo (b : Bottom Q) (p : WCyl) : b.symm.lift (b.lift p) = p := by
  have he : b.symm.lift ∘ b.lift = id := by
    apply unique (b.symm.lift.continuous.comp b.lift.continuous) continuous_id _ (0,wp)
    · simp only [Function.comp_apply,zero,id_eq]
    · intro q
      simp only [Function.comp_apply,projects,Homeomorph.symm_apply_apply,id_eq]
  exact congrFun he p

theorem translate (b : Bottom Q) (t : unitInterval) (w : W) (n : ℤ) :
    b.lift (t,translateW n w) = ((b.lift (t,w)).1,translateW n (b.lift (t,w)).2) := by
  let T : WCyl → WCyl := fun q => (q.1,translateW n q.2)
  have hT : Continuous T := by unfold T translateW; fun_prop
  have hT' (q : WCyl) : cylProj (T q) = cylProj q := Prod.ext rfl (proj_translateW n _)
  have he : b.lift ∘ T = T ∘ b.lift := by
    refine unique (b.lift.continuous.comp hT) (hT.comp b.lift.continuous) ?_ (0,w) ?_
    · intro p
      simp only [Function.comp_apply,projects,hT']
    · simp only [Function.comp_apply, T, zero]
  exact congrFun he (t,w)

theorem fixed (b : Bottom Q) (t : unitInterval) (w : W)
    (h : ∀ s : unitInterval, Q (s,proj w) = (s,proj w)) : b.lift (t,w) = (t,w) := by
  have he : (fun s : unitInterval => b.lift (s,w)) = (fun s => (s,w)) := by
    apply unique (b.lift.continuous.comp (continuous_id.prodMk continuous_const))
      (continuous_id.prodMk continuous_const) _ 0 (b.zero w)
    exact fun s => (b.projects (s,w)).trans (h s)
  exact congrFun he t

theorem terminal (b : Bottom Q) (f : ↥Rel)
    (ht : ∀ v, Q (1,v) = (1,f.val v)) (hw : ∀ t, Q (t,proj wp) = (t,proj wp)) (w : W) :
    b.lift (1,w) = (1,liftW f w) := by
  have he : (fun w : W => b.lift (1,w)) = (fun w => (1,liftW f w)) := by
    refine unique (b.lift.continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_const.prodMk (liftW f).continuous) ?_ wp ?_
    · intro z
      exact ((b.projects (1,z)).trans (ht _)).trans (Prod.ext rfl (proj_liftW f z).symm)
    · rw [b.fixed _ _ hw, liftW_wp]
  exact congrFun he w

/-- Smoothness in the product charts of the covering. Since spatial chart
changes upstairs are translations, the normalized lift tests all those charts.
No condition is imposed beyond the closed domain. -/
def coords (b : Bottom Q) (q : StripCyl) : StripCyl :=
  if h : q ∈ solidCyl then cylInc (b.lift (⟨q.1,h.1⟩,asW q.2 h.2)) else q

theorem coords_inc (b : Bottom Q) (q : WCyl) :
    b.coords (cylInc q) = cylInc (b.lift q) := by
  rw [coords,dite_eq_left (show cylInc q ∈ solidCyl from ⟨q.1.property,disk_le _⟩)]
  rfl

end Bottom

structure TubePseudo (f : RS) (Q : VCylMap) : Prop where
  bot : Bottom Q
  top : ∀ v, Q (1,v) = (1,f.val.val v)
  side : ∀ (t : unitInterval) v, v ∈ bdry → Q (t,v) = (t,v)
  smooth : ContDiffOn ℝ ∞ bot.coords solidCyl
  inv : ContDiffOn ℝ ∞ bot.symm.coords solidCyl

theorem TubePseudo.symm {f : RS} {Q : VCylMap} (h : TubePseudo f Q) :
    TubePseudo f⁻¹ Q.symm where
  bot := h.bot.symm
  top v := Q.symm_apply_eq.mpr (by
    rw [h.top]
    exact Prod.ext rfl (f.val.val.apply_symm_apply v).symm)
  side t v hv := Q.symm_apply_eq.mpr (h.side t v hv).symm
  smooth := h.inv
  inv := h.smooth

def SideCollar (Q : VCylMap) : Prop :=
  ∃ r : ℝ, r < 1 ∧ ∀ (t : unitInterval) (v : V), r ≤ ‖v.2.val‖ → Q (t,v) = (t,v)

theorem SideCollar.symm {Q : VCylMap} (h : SideCollar Q) : SideCollar Q.symm := by
  obtain ⟨r,hr,h⟩ := h
  exact ⟨r,hr,fun t v hv => Q.symm_apply_eq.mpr (h t v hv).symm⟩

abbrev StripPseudo (f : RS) (P : CylMap) : Prop := PseudoOnStrip (preferred f.val) P

theorem StripPseudo.symm {f : RS} {P : CylMap} (h : StripPseudo f P) :
    StripPseudo f⁻¹ P.symm := by
  change PseudoOnStrip (preferred (f.val⁻¹)) P.symm
  rw [map_inv,Homeomorph.inv_def]
  exact PseudoOnStrip.symm h

end Niu
